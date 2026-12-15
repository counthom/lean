import Holant.ResidualPowers

/-!
# Extension from diagrams to their cones

Use the usual zero locus of the vanishing ideal of all matrix entries, jointly
over the original labels and all sectors. One determinant polynomial tests the
invertibility of every block of the selected sum. On its complement the homogeneous
adjugate identities can be checked directly by polynomial evaluation.
-/

namespace Holant.Residual
open Matrix MvPolynomial

variable {α I J : Type*} {V : α → Type*}

/-- Original label, sector, row and column. -/
abbrev FamilyIndex (I : Type*) (V : α → Type*) := I × (Σ a, V a × V a)

def familyEntries (T : I → Blocks V) (p : FamilyIndex I V) : ℂ :=
  blockEntries (T p.1) p.2

/-- Zariski closure of a set of block families. -/
def familyClosure (S : Set (I → Blocks V)) : Set (I → Blocks V) :=
  zClosure familyEntries S

section Polynomials

noncomputable def genericMember (V : α → Type*) (i : I) (a : α) :
    Matrix (V a) (V a) (MvPolynomial (FamilyIndex I V) ℂ) :=
  Matrix.of fun r s => X (i, ⟨a, r, s⟩)

variable [Fintype J] [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]

noncomputable def genericSum (V : α → Type*) [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
    (σ : J → I) (a : α) : Matrix (V a) (V a) (MvPolynomial (FamilyIndex I V) ℂ) :=
  ∑ j, genericMember V (σ j) a

noncomputable def genericAdj (V : α → Type*) [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
    (σ : J → I) (i : I) (a : α) : Matrix (V a) (V a) (MvPolynomial (FamilyIndex I V) ℂ) :=
  genericMember V i a * (genericSum V σ a).adjugate

theorem eval_member (T : I → Blocks V) (i : I) (a : α) :
    (eval (familyEntries T)).mapMatrix (genericMember V i a) = T i a := by
  ext r s
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, genericMember, Matrix.of_apply,
    eval_X, familyEntries, blockEntries]

theorem eval_sum (T : I → Blocks V) (σ : J → I) (a : α) :
    (eval (familyEntries T)).mapMatrix (genericSum V σ a) = selectedSum σ T a := by
  simp only [genericSum, map_sum, eval_member, selectedSum]

theorem eval_adj (T : I → Blocks V) (σ : J → I) (i : I) (a : α) :
    (eval (familyEntries T)).mapMatrix (genericAdj V σ i a) = byAdjugate σ T i a := by
  rw [genericAdj, map_mul, RingHom.map_adjugate, eval_sum, eval_member]
  rfl

theorem eval_trace_defect (T : I → Blocks V) (σ : J → I) (a : α) (i j : I) :
    eval (familyEntries T) (traceDefect (genericAdj V σ i a) (genericAdj V σ j a)) =
      traceDefect (byAdjugate σ T i a) (byAdjugate σ T j a) := by
  rw [map_traceDefect, eval_adj, eval_adj]

theorem eval_power_defect (T : I → Blocks V) (σ : J → I) (a : α) (i : I) (r s : V a) :
    eval (familyEntries T) (powerDefect (genericAdj V σ i a) r s) =
      powerDefect (byAdjugate σ T i a) r s := by
  change (eval (familyEntries T)).mapMatrix (powerDefect (genericAdj V σ i a)) r s = _
  rw [map_powerDefect, eval_adj]

variable [Fintype α]

noncomputable def sumDet (V : α → Type*) [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
    (σ : J → I) : MvPolynomial (FamilyIndex I V) ℂ := ∏ a, (genericSum V σ a).det

theorem eval_sumDet_ne_zero_iff (T : I → Blocks V) (σ : J → I) :
    eval (familyEntries T) (sumDet V σ) ≠ 0 ↔ FullSum σ T := by
  simp only [sumDet, map_prod, RingHom.map_det, eval_sum, Finset.prod_ne_zero_iff,
    Finset.mem_univ, forall_true_left, FullSum, isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

end Polynomials

variable [Fintype J] [Fintype α] [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
  [∀ a, Nonempty (V a)]

/-- The selected sum may be singular on part of the original set or of the closure. -/
theorem controls_of_closure {S : Set (I → Blocks V)} {σ : J → I} {T : I → Blocks V}
    (hs : ∀ F ∈ S, Controls σ F) (ht : T ∈ familyClosure S) : Controls σ T := by
  apply controls_iff_adjugate.mpr
  intro hu a i
  have hd := (eval_sumDet_ne_zero_iff T σ).mpr hu
  constructor
  · intro j
    rw [← eval_trace_defect]
    apply zClosure_on_open ht _ _ hd
    intro F hf hing
    rw [eval_trace_defect]
    exact (controls_iff_adjugate.mp (hs F hf)
      ((eval_sumDet_ne_zero_iff F σ).mp hing) a i).1 j
  · ext r s
    rw [Matrix.zero_apply, ← eval_power_defect]
    apply zClosure_on_open ht _ _ hd
    intro F hf hing
    rw [eval_power_defect, (controls_iff_adjugate.mp (hs F hf)
      ((eval_sumDet_ne_zero_iff F σ).mp hing) a i).2, Matrix.zero_apply]

end Holant.Residual
