import Holant.TiedEntries

/-! # A cut on a grid of identical tensors -/

open Matrix
noncomputable section
namespace Holant.Layout.Tied
open Classical Replica Residual
variable {I K : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
    {U : I → Type} [∀ j, Fintype (U j)] [∀ j, DecidableEq (U j)]

abbrev Grid (K : Type) (U : I → Type) (a : K × I) := U a.2

def arrange (K : Type) (U : I → Type) :
    (K → ∀ i, U i) ≃ (∀ p, Grid K U p) where
  toFun z p := z p.1 p.2
  invFun z k j := z (k,j)
  left_inv _ := rfl
  right_inv _ := rfl

def repeatOn (K : Type) [Fintype K] (x : (∀ i, U i) → ℂ) (z : ∀ p, Grid K U p) :=
  ∏ k, x ((arrange K U).symm z k)

omit [Fintype K] [Fintype I] [∀ j, Fintype (U j)] [∀ j, DecidableEq (U j)] in
theorem replaced (z : K → ∀ i, U i) (k : K) (i : I) (b : U i) (l : K) :
    (arrange K U).symm (Function.update (arrange K U z) (k,i) b) l =
      if l = k then Function.update (z k) i b else z l := by
  funext j
  change Function.update (arrange K U z) (k,i) b (l,j) = _
  by_cases a : l = k
  · subst l
    rw [ite_eq_left rfl]
    by_cases v : j = i
    · subst j; rw [Function.update_self,Function.update_self]
    rw [Function.update_of_ne (show (k,j) ≠ (k,i) from fun e => v (congrArg Prod.snd e)),
      Function.update_of_ne v]
    rfl
  rw [Function.update_of_ne (show (l,j) ≠ (k,i) from fun e => a (congrArg Prod.fst e)),
    ite_eq_right a]
  rfl

omit [Fintype I] [∀ j, Fintype (U j)] in
theorem entry_repeat (x y : (∀ j, U j) → ℂ) (k : K) (i : I) (a b : U i)
    (z : K → ∀ i, U i) :
    entry (k,i) (repeatOn K x) (repeatOn K y) a b (arrange K U z) =
      ∏ l, if l = k then entry i x y a b (z l) else x (z l) * y (z l) := by
  rw [entry,repeatOn,repeatOn,Equiv.symm_apply_apply]
  change (if z k i = a then _ else _) = _
  rw [← Finset.prod_mul_distrib,prod_others _ k,prod_others _ k]
  simp only [replaced,ite_eq_left,entry]
  by_cases h : z k i = a
  · simp [h,show ∀ j : Neighbour k, j.val ≠ k from fun j => j.property]
  simp [h]

theorem kernel_repeat (x y : (∀ j, U j) → ℂ) (k : K) (i : I) :
    kernel (k,i) (repeatOn K x) (repeatOn K y) =
      (kernel i x y).trace ^ Fintype.card (Neighbour k) • kernel i x y := by
  ext a b
  rw [Matrix.smul_apply,smul_eq_mul,mul_comm]
  change (∑ z, entry _ _ _ a b z) = (∑ z, entry i x y a b z) * _
  rw [← Equiv.sum_comp (arrange K U)]
  simp_rw [entry_repeat]
  rw [← Fintype.prod_sum (fun l z => if l = k then entry i x y a b z else x z * y z),
    prod_others _ k,kernel_trace]
  simp [show ∀ j : Neighbour k, j.val ≠ k from fun j => j.property]

end Holant.Layout.Tied
