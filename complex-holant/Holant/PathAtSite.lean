import Holant.PathRecurrence

/-! # Reindexing local transfers and full-rank marginals -/

open Matrix
noncomputable section
namespace Holant.Layout.Path
open Classical Replica Residual Function

variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

omit [∀ i, DecidableEq (V i)] in
theorem move_at (v : (∀ i, V i) → ℂ) (i : I) (j : Neighbour i)
    (X : Sq (V i)) (Y : Sq (V j.val)) :
    moveRight (rowAt v i)ᵀ j X Y ↔ Moves v i j.val X Yᵀ := by
  rw [moveRight,transpose_transpose]
  exact (turn_carries (rowAt v i) j X Y).trans (move_at_iff v i j X Yᵀ).symm

theorem full_at (v : (∀ i, V i) → ℂ) (i : I) (j : Neighbour i)
    (h : IsUnit (rowAt v j.val * (rowAt v j.val)ᴴ)) :
    IsUnit (Join.flatten (sliceSite (rowAt v i)ᵀ j) * (Join.flatten (sliceSite (rowAt v i)ᵀ j))ᴴ) := by
  apply (row_full_iff _).mpr
  intro X Y e
  apply (row_full_iff _).mp h
  ext a w
  let t := putSite j.val a w
  let z : ∀ l, Others (Others V i) j l := fun l => t l.val.val
  have he (r : V j.val) : putSite i (t i) (putSite j r z) = putSite j.val r w := by
    let x : ∀ k, Others V i k := fun k => t k.val
    have hu : update x j r = putSite j r z := by
      have hu := putSite_update j (x j) z r
      rw [show putSite j (x j) z = x from putSite_all j x] at hu
      exact hu
    rw [← hu,← putSite_other,show putSite i (t i) x = t from putSite_all i t]
    exact putSite_update _ _ _ _
  have hx := congrArg (fun M => M a (z,t i)) e
  simpa only [mul_apply,Join.flatten,of_apply,sliceSite,transpose_apply,rowAt,he] using hx

end Holant.Layout.Path
