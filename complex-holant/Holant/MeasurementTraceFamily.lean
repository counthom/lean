import Holant.MeasurementFamilies

/-!
# Disjoint families of matrix representations

A system of sector representations has a common supporting idempotent.
Restricting to its named image gives a unital representation. The
restriction preserves each spectator multiplicity, and the original
gates are recovered using the two maps of the image rule.
-/

namespace Holant.Measurement
open Matrix
noncomputable section

variable {W A B I : Type} {D : B → Type}
  [Fintype W] [Fintype A] [∀ b, Fintype (D b)] [∀ b, DecidableEq (D b)]

structure TraceFamily (W : Type) (D : B → Type) [Fintype W] [∀ b, Fintype (D b)] where
  E : ∀ b, TraceEmbedding (D b) W
  off : ∀ {b c : B}, b ≠ c → ∀ X Y, (E b).repr X * (E c).repr Y = 0

namespace TraceFamily
variable (F : TraceFamily W D) [Fintype B]

def support : Sq W := ∑ b, (F.E b).repr 1

omit [∀ b, DecidableEq (D b)] in
theorem select (M : ∀ b, Sq (D b)) (b : B) (X : Sq (D b)) :
    (F.E b).repr X * (∑ c, (F.E c).repr (M c)) = (F.E b).repr (X * M b) := by
  rw [Matrix.mul_sum, Fintype.sum_eq_single b, (F.E b).mul]
  exact fun _ h => F.off h.symm _ _

omit [∀ b, DecidableEq (D b)] in
theorem selected (M : ∀ b, Sq (D b)) (b : B) (X : Sq (D b)) :
    (∑ c, (F.E c).repr (M c)) * (F.E b).repr X = (F.E b).repr (M b * X) := by
  rw [Matrix.sum_mul, Fintype.sum_eq_single b, (F.E b).mul]
  exact fun _ h => F.off h _ _

theorem left (b : B) (X : Sq (D b)) : F.support * (F.E b).repr X = (F.E b).repr X := by
  rw [support, F.selected (fun _ => 1), Matrix.one_mul]

theorem right (b : B) (X : Sq (D b)) : (F.E b).repr X * F.support = (F.E b).repr X := by
  rw [support, F.select (fun _ => 1), Matrix.mul_one]

theorem idempotent : IsIdempotentElem F.support := by
  show F.support * F.support = F.support
  conv_lhs => arg 2; rw [support]
  rw [Matrix.mul_sum]
  simp only [F.left]
  rfl

theorem nonzero [Nonempty B] [∀ b, Nonempty (D b)] : F.support ≠ 0 := by
  obtain ⟨b⟩ := ‹Nonempty B›
  intro hz
  have hh := F.left b 1
  rw [hz, Matrix.zero_mul, ← map_zero (F.E b).repr] at hh
  exact zero_ne_one ((F.E b).injective hh)

variable {V : Matrix W A ℂ} {R : Matrix A W ℂ} (h : V * R = F.support)

def restrict : TraceFamily A D where
  E b :=
    { repr :=
        { toFun := fun X => R * (F.E b).repr X * V
          map_add' := fun X Y => by rw [map_add, Matrix.mul_add, Matrix.add_mul]
          map_smul' := fun z X => by rw [map_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl }
      mul X Y := by
        change R * (F.E b).repr (X * Y) * V =
          R * (F.E b).repr X * V * (R * (F.E b).repr Y * V)
        rw [← Matrix.mul_assoc (R * _ * V), ← Matrix.mul_assoc (R * _ * V),
          Matrix.mul_assoc (R * _) V, h, Matrix.mul_assoc R _ F.support, F.right,
          (F.E b).mul]
        simp only [Matrix.mul_assoc]
      copies := (F.E b).copies
      positive := (F.E b).positive
      trace X := by
        change (R * (F.E b).repr X * V).trace = _
        rw [trace_mul_comm, ← Matrix.mul_assoc, h, F.left, (F.E b).trace] }
  off := by
    intro b c hbc X Y
    change R * (F.E b).repr X * V * (R * (F.E c).repr Y * V) = 0
    rw [← Matrix.mul_assoc (R * _ * V), ← Matrix.mul_assoc (R * _ * V),
      Matrix.mul_assoc (R * _) V, h, Matrix.mul_assoc R _ F.support, F.right,
      Matrix.mul_assoc R, F.off hbc, Matrix.mul_zero, Matrix.zero_mul]

theorem restrict_repr (b : B) (X : Sq (D b)) :
    ((F.restrict h).E b).repr X = R * (F.E b).repr X * V := rfl

theorem recover (b : B) (X : Sq (D b)) :
    V * ((F.restrict h).E b).repr X * R = (F.E b).repr X := by
  rw [F.restrict_repr, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h, F.left, Matrix.mul_assoc,
    h, F.right]

theorem restrict_support [DecidableEq A] (g : R * V = 1) : (F.restrict h).support = 1 := by
  simp only [support, F.restrict_repr, ← Matrix.sum_mul, ← Matrix.mul_sum]
  change R * F.support * V = 1
  rw [← h, ← Matrix.mul_assoc, g, Matrix.one_mul, g]

variable {k : Subfield ℂ} {Γ : Menu} {a : Bundle I} {w : Bundle W} {u : Bundle A} {r : Bundle B}
  {M : ∀ b, I → Sq (D b)}

theorem display_restrict (hm : SectorDisplay k Γ r a w F.E M)
    (hv : HasMap k Γ w u V) (hr : HasMap k Γ u w R) :
    SectorDisplay k Γ r a u (F.restrict h).E M :=
  Exposed.coordinates hm hr hv

theorem display_recover (hm : SectorDisplay k Γ r a u (F.restrict h).E M)
    (hv : HasMap k Γ w u V) (hr : HasMap k Γ u w R) :
    SectorDisplay k Γ r a w F.E M := by
  have hh := Exposed.coordinates hm hv hr
  simp only [F.recover] at hh
  exact hh

end TraceFamily
end
end Holant.Measurement
