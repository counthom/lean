import Holant.MeasurementFactors

/-!
# Matrix coordinates with a spectator

The physical space may carry several copies of a matrix algebra. The
embedding preserves products and multiplies traces by a fixed positive
integer. No adjoint on that physical space and no field condition on the
chosen coordinates are required.
-/

namespace Holant.Measurement
open Matrix
open scoped Kronecker ComplexOrder
noncomputable section

variable {D W A : Type} [Fintype D] [Fintype W]

structure TraceEmbedding (D W : Type) [Fintype D] [Fintype W] where
  repr : Sq D →ₗ[ℂ] Sq W
  mul : ∀ X Y, repr (X * Y) = repr X * repr Y
  copies : ℕ
  positive : 0 < copies
  trace : ∀ X, (repr X).trace = (copies : ℂ) * X.trace

namespace TraceEmbedding
variable (E : TraceEmbedding D W)

theorem copies_ne_zero : (E.copies : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr E.positive.ne'

theorem injective : Function.Injective E.repr := by
  apply (injective_iff_map_eq_zero _).mpr
  intro X hx
  have he := E.trace (Xᴴ * X)
  rw [E.mul, hx, Matrix.mul_zero, trace_zero] at he
  exact trace_conjTranspose_mul_self_eq_zero_iff.mp
    ((mul_eq_zero.mp he.symm).resolve_left E.copies_ne_zero)

theorem normalized (X : Sq D) : (E.copies : ℂ)⁻¹ * (E.repr X).trace = X.trace := by
  rw [E.trace, inv_mul_cancel_left₀ E.copies_ne_zero]

theorem normalize (X : Sq D) : Measurement.normalize (E.repr X) = E.repr (Measurement.normalize X) := by
  rw [Measurement.normalize, Measurement.normalize, ← E.mul, E.trace, E.trace,
    mul_div_mul_left _ _ E.copies_ne_zero, map_smul]

theorem map_idempotent {X : Sq D} (h : IsIdempotentElem X) : IsIdempotentElem (E.repr X) := by
  show E.repr X * E.repr X = _
  rw [← E.mul, h.eq]

variable [Fintype A]

def after (F : TraceEmbedding A D) : TraceEmbedding A W where
  repr := E.repr.comp F.repr
  mul X Y := by simp only [LinearMap.comp_apply, E.mul, F.mul]
  copies := E.copies * F.copies
  positive := Nat.mul_pos E.positive F.positive
  trace X := by simp only [LinearMap.comp_apply, E.trace, F.trace, Nat.cast_mul, mul_assoc]

def coordinates [DecidableEq D] (U : Matrix W D ℂ) (V : Matrix D W ℂ) (h : V * U = 1) :
    TraceEmbedding D W where
  repr :=
    { toFun := fun X => U * X * V
      map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
  mul X Y := by
    change U * (X * Y) * V = U * X * V * (U * Y * V)
    rw [← Matrix.mul_assoc (U * X * V), ← Matrix.mul_assoc (U * X * V),
      Matrix.mul_assoc (U * X) V, h, Matrix.mul_one, Matrix.mul_assoc U X Y]
  copies := 1
  positive := Nat.one_pos
  trace X := by
    change (U * X * V).trace = _
    rw [trace_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul, Nat.cast_one, one_mul]

def spectator (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] :
    TraceEmbedding D (D × A) where
  repr :=
    { toFun := fun X => X ⊗ₖ 1
      map_add' := fun X Y => add_kronecker _ _ _
      map_smul' := fun c X => smul_kronecker _ _ _ }
  mul X Y := by
    change (X * Y) ⊗ₖ (1 : Sq A) = (X ⊗ₖ 1) * (Y ⊗ₖ 1)
    rw [← mul_kronecker_mul, Matrix.mul_one]
  copies := Fintype.card A
  positive := Fintype.card_pos
  trace X := by
    change (X ⊗ₖ (1 : Sq A)).trace = _
    rw [trace_kronecker, Matrix.trace_one, mul_comm]

def spectatorLeft (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] :
    TraceEmbedding D (A × D) where
  repr :=
    { toFun := fun X => 1 ⊗ₖ X
      map_add' := fun X Y => kronecker_add _ _ _
      map_smul' := fun c X => kronecker_smul _ _ _ }
  mul X Y := by
    change ((1 : Sq A) ⊗ₖ (X * Y)) = (1 ⊗ₖ X) * (1 ⊗ₖ Y)
    rw [← mul_kronecker_mul, Matrix.mul_one]
  copies := Fintype.card A
  positive := Fintype.card_pos
  trace X := by
    change ((1 : Sq A) ⊗ₖ X).trace = _
    rw [trace_kronecker, Matrix.trace_one]

end TraceEmbedding

variable {B : Type} {T : B → Type} [∀ b, Fintype (T b)] [∀ b, DecidableEq (T b)]

def Corners.embedding (S : Corners W T) (b : B) : TraceEmbedding (T b) W :=
  TraceEmbedding.coordinates (S.put b) (S.read b) (S.same b)

end
end Holant.Measurement
