import Holant.MeasurementTraceFamily
import Holant.MatrixUnits

/-!
# Matrix units for several disjoint represented algebras

After restricting to the common support, the physical space carries a
unital product of the displayed algebras. Its simple summands have the
dependent sum of the old indices, including differing matrix sizes.
-/

namespace Holant.Measurement.TraceFamily
open Matrix Classical
noncomputable section

variable {W B I : Type} {D : B → Type}
  [Fintype W] [DecidableEq W] [Fintype B] [∀ b, Fintype (D b)] [∀ b, DecidableEq (D b)]
  (F : TraceFamily W D) (h : F.support = 1)

/-- The simultaneous representation of the full matrix spaces. -/
def assemble : (∀ b, Sq (D b)) →ₐ[ℂ] Sq W where
  toFun X := ∑ b, (F.E b).repr (X b)
  map_zero' := by simp
  map_add' X Y := by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_one' := h
  map_mul' X Y := by
    rw [Matrix.sum_mul]
    exact Finset.sum_congr rfl fun b _ => (F.select Y b (X b)).symm
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    simp only [Pi.smul_apply, Pi.one_apply, map_smul, ← Finset.smul_sum]
    exact congrArg (z • ·) h

theorem assemble_injective : Function.Injective (F.assemble h) := by
  intro X Y he
  funext b
  apply (F.E b).injective
  have hh := congrArg ((F.E b).repr 1 * ·) he
  change (F.E b).repr 1 * (∑ c, (F.E c).repr (X c)) =
    (F.E b).repr 1 * (∑ c, (F.E c).repr (Y c)) at hh
  rwa [F.select X, F.select Y, Matrix.one_mul, Matrix.one_mul] at hh

theorem assemble_single (b : B) (X : Sq (D b)) :
    F.assemble h (Pi.single b X) = (F.E b).repr X := by
  change ∑ c, (F.E c).repr ((Pi.single (M := fun b => Sq (D b)) b X) c) = _
  rw [Fintype.sum_eq_single b, Pi.single_eq_same]
  exact fun c hc => by rw [Pi.single_eq_of_ne hc, map_zero]

variable {C : ∀ b, Subalgebra ℂ (Sq (D b))} (d : ∀ b, MatrixSystem (C b))

abbrev Pieces := Σ b, (d b).X
abbrev Piece (p : Pieces d) := (d p.1).D p.2

def components : (∀ p : Pieces d, Sq (Piece d p)) →ₐ[ℂ] ∀ b, Sq (D b) where
  toFun X b := (d b).into (fun j => X ⟨b, j⟩)
  map_zero' := by funext b; exact map_zero (d b).into
  map_one' := by funext b; exact map_one (d b).into
  map_add' X Y := by
    funext b
    exact map_add (d b).into (fun j => X ⟨b, j⟩) (fun j => Y ⟨b, j⟩)
  map_mul' X Y := by
    funext b
    exact map_mul (d b).into (fun j => X ⟨b, j⟩) (fun j => Y ⟨b, j⟩)
  commutes' z := by
    funext b
    exact (d b).into.commutes z

omit [Fintype B] in
theorem components_injective : Function.Injective (components d) := by
  intro X Y he
  funext ⟨b, j⟩
  have hh : (d b).into (fun j => X ⟨b, j⟩) = (d b).into (fun j => Y ⟨b, j⟩) := congrFun he b
  exact congrFun ((d b).inj hh) j

def whole : (∀ p : Pieces d, Sq (Piece d p)) →ₐ[ℂ] Sq W :=
  (F.assemble h).comp (components d)

abbrev system : MatrixSystem (F.whole h d).range where
  X := Pieces d
  D := Piece d
  alg := (AlgEquiv.ofInjective (F.whole h d)
    ((F.assemble_injective h).comp (components_injective d))).symm

theorem whole_apply (X : ∀ p : Pieces d, Sq (Piece d p)) :
    F.whole h d X = ∑ b, (F.E b).repr ((d b).into (fun j => X ⟨b, j⟩)) := rfl

omit [Fintype B] in
theorem components_central [DecidableEq (Pieces d)] (b : B) (j : (d b).X) :
    components d (Pi.single ⟨b, j⟩ 1) = Pi.single b ((d b).central j) := by
  funext c
  change (d c).into (fun t => (Pi.single (M := fun p : Pieces d => Sq (Piece d p))
    ⟨b, j⟩ 1) ⟨c, t⟩) = _
  by_cases he : c = b
  · subst c
    rw [Pi.single_eq_same, MatrixSystem.central]
    congr 1
    funext t
    by_cases hj : t = j
    · subst t
      simp
    · rw [Pi.single_eq_of_ne (by exact fun e => hj (eq_of_heq (Sigma.mk.inj_iff.mp e).2)),
        Pi.single_eq_of_ne hj]
  · rw [Pi.single_eq_of_ne he, ← map_zero (d c).into]
    congr 1
    funext t
    exact Pi.single_eq_of_ne (fun e => he (congrArg Sigma.fst e)) _

theorem system_into (L : ∀ p : Pieces d, Sq (Piece d p)) :
    (F.system h d).into L = F.assemble h (components d L) := rfl

theorem system_central (b : B) (j : (d b).X) :
    (F.system h d).central ⟨b, j⟩ = (F.E b).repr ((d b).central j) := by
  conv_lhs => unfold MatrixSystem.central
  rw [F.system_into, components_central, F.assemble_single]

end
end Holant.Measurement.TraceFamily
