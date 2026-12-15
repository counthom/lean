import Holant.FixedCircuits
import Holant.StrandRows

/-!
# Leaving the slots of a product open

An action on the individual factors is a single action on their
product. For unit vectors, each one-factor marginal is unchanged.
-/

open Matrix
noncomputable section
namespace Holant.Layout.OpenProduct
open Classical Replica Residual Strand
variable {I : Type} [Fintype I] [DecidableEq I] {U : I → Type} [∀ i, Fintype (U i)]

def tensor (v : ∀ i, U i → ℂ) (z : ∀ i, U i) := ∏ i, v i (z i)

theorem act (v : ∀ i, U i → ℂ) (M : ∀ i, Sq (U i)) :
    across M *ᵥ tensor v = tensor (fun i => M i *ᵥ v i) := by
  funext x
  simp only [tensor,mulVec,dotProduct,across,of_apply,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i z => M i (x i) z * v i z)).symm

theorem inner_tensor (v w : ∀ i, U i → ℂ) :
    star (tensor v) ⬝ᵥ tensor w = ∏ i, star (v i) ⬝ᵥ w i := by
  simp only [tensor,dotProduct,Pi.star_apply,Complex.star_def,map_prod,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i z => star (v i z) * w i z)).symm

theorem inner_axis [∀ i, DecidableEq (U i)] (v : ∀ i, U i → ℂ)
    (n : ∀ i, star (v i) ⬝ᵥ v i = 1) (i : I) (M : Sq (U i)) :
    star (tensor v) ⬝ᵥ (axis i M *ᵥ tensor v) = star (v i) ⬝ᵥ (M *ᵥ v i) := by
  rw [axis_tensor,act,inner_tensor,Finset.prod_eq_single i]
  · rw [Function.update_self]
  · intro j _ e
    rw [Function.update_of_ne e,one_mulVec,n]
  · simp

theorem pack_moment [∀ i, DecidableEq (U i)] {w : ∀ i, Bundle (U i)}
    (p : Packing w) (v : ∀ i, U i → ℂ) (n : ∀ i, star (v i) ⬝ᵥ v i = 1)
    (M : ArrayM) :
    moment M (tab p.slots (tensor v ∘ p.place.symm)) =
      ∑ i, moment M (tab (w i) (v i)) := by
  rw [p.moment_eq,Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← axis_trace,inner_axis _ n,table_moment]

end Holant.Layout.OpenProduct
