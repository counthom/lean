import Holant.PackedRows
import Holant.ResidualAcross

/-! # Changing the frames before or after selecting the first axis -/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Layout
open Classical Residual

variable {I A B : Type} [DecidableEq I] {U W : I → Type}
  (L : ∀ i, Matrix (W i) (U i) ℂ)

def atSite (W : I → Type) (i : I) :
    (W i × (∀ j, Others W i j)) ≃ (∀ k, W k) where
  toFun p := putSite i p.1 p.2
  invFun x := (x i,fun j => x j.val)
  left_inv p := by
    refine Prod.ext ?_ (funext fun j => ?_)
    · simp [putSite]
    · simp [putSite,j.property]
  right_inv x := putSite_all i x

variable [Fintype I]

def exceptAt (i : I) := across (fun j : Neighbour i => L j.val)

theorem atSite_entry (i : I) (x : ∀ j, W j) (y : ∀ j, U j) :
    across L x y = L i (x i) (y i) *
      exceptAt L i (fun j => x j.val) (fun j => y j.val) :=
  prod_others (fun j => L j (x j) (y j)) i

variable [∀ i, Fintype (U i)]

theorem row_frame (i : I) (v : (∀ j, U j) → ℂ) :
    rowAt (across L *ᵥ v) i = L i * rowAt v i * (exceptAt L i)ᵀ := by
  ext a x
  change (∑ y, across L (atSite W i (a,x)) y * v y) = _
  rw [← (atSite U i).sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
  simp only [mul_apply,Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ => ?_
  rw [atSite_entry L i]
  change L i ((atSite W i).symm (atSite W i (a,x))).1
    ((atSite U i).symm (atSite U i (b,y))).1 *
    exceptAt L i ((atSite W i).symm (atSite W i (a,x))).2
      ((atSite U i).symm (atSite U i (b,y))).2 * _ = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,transpose_apply]
  exact mul_right_comm _ _ _

omit [∀ i, Fintype (U i)] in
def part (s : Finset I) := across (fun j : s => L j.val)

omit [∀ i, Fintype (U i)] in
def remain (s : Finset I) := across (fun j : {i // i ∉ s} => L j.val)

omit [∀ i, Fintype (U i)] in
theorem split_entry {i : I} {s : Finset I} (h : i ∉ s)
    (x : (W i × Slice W s) × Rest W (insert i s))
    (y : (U i × Slice U s) × Rest U (insert i s)) :
    across L (coordinatesAt W h x) (coordinatesAt U h y) =
      (L i (x.1.1) (y.1.1) * part L s x.1.2 y.1.2) * remain L (insert i s) x.2 y.2 := by
  let R (u : (W i × Slice W s) × Rest W (insert i s))
      (v : (U i × Slice U s) × Rest U (insert i s)) :=
    (L i u.1.1 v.1.1 * part L s u.1.2 v.1.2) * remain L (insert i s) u.2 v.2
  refine Eq.trans (b := R ((coordinatesAt W h).symm (coordinatesAt W h x))
    ((coordinatesAt U h).symm (coordinatesAt U h y))) ?_ (by simp [R])
  exact prod_split (fun j => L j (coordinatesAt W h x j) (coordinatesAt U h y j)) h

variable [Fintype B]

theorem cut_frame (E : Matrix A B ℂ) (v : Matrix B (∀ j, U j) ℂ)
    {i : I} {s : Finset I} (h : i ∉ s) :
    slotCut (E * v * (across L)ᵀ) h =
      (E ⊗ₖ (L i ⊗ₖ part L s)) * slotCut v h * (remain L (insert i s))ᵀ := by
  ext ⟨a,b,t⟩ r
  change (E*v*(across L)ᵀ) a (coordinatesAt W h ((b,t),r)) = _
  rw [mul_apply,← (coordinatesAt U h).sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
  simp only [mul_apply,Finset.sum_mul,Fintype.sum_prod_type,transpose_apply,kroneckerMap_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  rw [split_entry]
  simp only [slotCut,segmented,of_apply]
  ring

end Holant.Layout
