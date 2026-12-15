import Holant.PowerReturn

/-! # Applying product changes to a grouped tensor -/

open Matrix
noncomputable section
namespace Holant.Layout.Tied
open Classical Replica Residual
variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
    {C : I → Type} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    {U V : I → Type} [∀ i, Fintype (U i)]
    {D W : (Σ i, C i) → Type} [∀ j, Fintype (D j)]

def arrangeSlots (c : ∀ i, (K → U i) ≃ (∀ j : C i, D ⟨i,j⟩)) :
    (K → ∀ i, U i) ≃ (∀ a, D a) where
  toFun x a := c a.1 (fun k => x k a.1) a.2
  invFun y k i := (c i).symm (fun j => y ⟨i,j⟩) k
  left_inv x := funext (fun k => funext (fun i => congrFun
    ((c i).symm_apply_apply (fun l => x l i)) k))
  right_inv y := funext (fun a => congrFun
    ((c a.1).apply_symm_apply (fun j => y ⟨a.1,j⟩)) a.2)

theorem product_change
    (c : ∀ i, (K → U i) ≃ (∀ j : C i, D ⟨i,j⟩))
    (d : ∀ i, (K → V i) ≃ (∀ j : C i, W ⟨i,j⟩))
    (L : ∀ i, Matrix (V i) (U i) ℂ) (R : ∀ a, Matrix (W a) (D a) ℂ)
    (h : ∀ i (x : K → V i) (y : K → U i),
      (∏ j, R ⟨i,j⟩ (d i x j) (c i y j)) = ∏ k, L i (x k) (y k))
    {u : (∀ i, U i) → ℂ} {v : (∀ a, D a) → ℂ}
    (m : ∀ z, v (arrangeSlots c z) = ∏ k, u (z k)) (z : K → ∀ i, V i) :
    (across R *ᵥ v) (arrangeSlots d z) = ∏ k, (across L *ᵥ u) (z k) := by
  rw [mulVec,dotProduct,← (arrangeSlots c).sum_comp]
  simp only [mulVec,dotProduct]
  rw [Fintype.prod_sum (fun k y => across L (z k) y * u y)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [m,Finset.prod_mul_distrib]
  refine congrArg (· * _) ?_
  simp only [across,of_apply,Fintype.prod_sigma]
  rw [Finset.prod_comm (s := Finset.univ (α := K))]
  exact Finset.prod_congr rfl fun i _ => h i (fun k => z k i) (fun k => w k i)

end Holant.Layout.Tied
