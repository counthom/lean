import Holant.PhasePhysical

/-!
# Sending the dummy wires through the sector conversions

A permutation preserving the sector maps works on the original
physical indices. No separate diagram for the sector bases is needed.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Measurement.Closing
open Classical Residual

variable {E M : Type} [Fintype E] [DecidableEq E] {V L : E → Type}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Fintype (L i)]

variable (V) (σ : Equiv.Perm E) (same : ∀ i, count V (σ i) = count V i)

def shift (x : Boundary V) : Boundary V := fun i => straight V σ same i (x (σ i))

omit [Fintype E] [DecidableEq E] [∀ i, DecidableEq (V i)] in
theorem shift_injective : Function.Injective (shift V σ same) := by
  intro x y he
  funext j
  obtain ⟨i,rfl⟩ := σ.surjective j
  exact (straight V σ same i).injective (congrFun he i)

omit [∀ i, DecidableEq (V i)] [DecidableEq E] in
theorem dummy_entry (x y : Boundary V) :
    dummy V σ same x y = delta (shift V σ same x) y := by
  by_cases h : shift V σ same x = y
  · subst y
    simp [dummy,shift,delta]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rw [delta,ite_eq_right h]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

variable {V} {U : E → Type} [∀ i, Fintype (U i)]
    (other : ∀ i, count U (σ i) = count U i) (L : ∀ i, Matrix (U i) (V i) ℂ)

def Preserves := ∀ i x y, L i (straight U σ other i x) (straight V σ same i y) = L (σ i) x y

omit [∀ i, DecidableEq (V i)] in
theorem commute (h : Preserves σ same other L) :
    dummy V σ same * (across L)ᵀ = (across L)ᵀ * dummy U σ other := by
  have he := shift_injective U σ other
  let e := Equiv.ofBijective _ (show Function.Bijective (shift U σ other)
    from ⟨he,Finite.surjective_of_injective he⟩)
  ext x y
  obtain ⟨z,rfl⟩ := e.surjective y
  change (dummy V σ same * (across L)ᵀ) x (shift U σ other z) = ((across L)ᵀ * dummy U σ other) x (shift U σ other z)
  simp only [mul_apply,dummy_entry,delta,ite_mul,mul_ite,zero_mul,mul_zero,
    he.eq_iff,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true,transpose_apply,one_mul,mul_one]
  change (∏ i, L i (shift U σ other z i) (shift V σ same x i)) = ∏ i, L i (z i) (x i)
  refine Eq.trans ?_ (Equiv.prod_comp σ (fun i => L i (z i) (x i)))
  exact Finset.prod_congr rfl fun i _ => h i _ _

end Holant.Measurement.Closing
