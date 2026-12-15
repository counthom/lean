import Holant.InputCatalogue

/-! # The matrix moment on a single slot -/

open Matrix
noncomputable section
namespace Holant.Layout
open Classical Replica Residual

variable {I : Type} [Fintype I] [DecidableEq I] {U : I → Type}
    [∀ i, Fintype (U i)] {w : ∀ i, Bundle (U i)}

def slotGram (v : (∀ i, U i) → ℂ) (i : I) := rowAt v i * (rowAt v i)ᴴ

theorem axis_trace (v : (∀ i, U i) → ℂ) (i : I) (M : Sq (U i)) :
    star v ⬝ᵥ (axis i M *ᵥ v) = (M * slotGram v i).trace := by
  let e := (Equiv.piSplitAt i U).symm
  have he (a : U i) (z : ∀ j, Others U i j) : e (a,z) = putSite i a z := by
    funext j
    by_cases h : j = i
    · subst j; simp [e,putSite]
    simp [e,putSite,h]
  have hx (a : U i) (z : ∀ j, Others U i j) :
      (axis i M *ᵥ v) (putSite i a z) = (M * rowAt v i) a z := by
    rw [axis_action,mul_apply]
    have ht : putSite i a z i = a := by simp [putSite]
    simp only [ht,putSite_update,rowAt,of_apply]
  rw [dotProduct,← e.sum_comp,Fintype.sum_prod_type,slotGram,← Matrix.mul_assoc,
    Matrix.trace]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [diag_apply,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [he,hx,Pi.star_apply,conjTranspose_apply,mul_comm]
  rfl

theorem Packing.moment_eq [∀ i, DecidableEq (U i)] (p : Packing w) (M : ArrayM) (v : p.ι → ℂ) :
    moment M (tab p.slots v) =
      ∑ i, (localSum M (w i) * slotGram (v ∘ p.place) i).trace := by
  have he : star v ⬝ᵥ (localSum M p.slots *ᵥ v) = star (v ∘ p.place) ⬝ᵥ
      ((localSum M p.slots).submatrix p.place p.place *ᵥ (v ∘ p.place)) := by
    rw [submatrix_mulVec_equiv,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id,
      dotProduct,← p.place.sum_comp,dotProduct]
    rfl
  rw [table_moment,he,p.local_eq,sum_mulVec,dotProduct_sum]
  exact Finset.sum_congr rfl fun _ _ => axis_trace _ _ _

end Holant.Layout
