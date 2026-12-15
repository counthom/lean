import Holant.SeparatedFull

/-! # Regrouping separate strands at an incidence -/

open Matrix
noncomputable section
namespace Holant.Layout.Strand
open Classical Replica Residual

variable {I : Type} {J : I → Type} {U V : ∀ i, J i → Type}

abbrev flat (U : ∀ i, J i → Type) (z : Σ i, J i) := U z.1 z.2
abbrev block (U : ∀ i, J i → Type) (i : I) := ∀ j, U i j

def collect (U : ∀ i, J i → Type) :
    (∀ z, flat U z) ≃ (∀ i, block U i) where
  toFun x i j := x ⟨i,j⟩
  invFun x z := x z.1 z.2
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype I] [∀ i, Fintype (J i)]

theorem group_matrix (M : ∀ i j, Matrix (U i j) (V i j) ℂ) :
    across (fun i => across (M i)) =
      (across (fun z : Σ i, J i => M z.1 z.2)).submatrix (collect U).symm (collect V).symm := by
  ext a b
  simp only [across,submatrix_apply,of_apply,Fintype.prod_sigma]
  rfl

variable [DecidableEq I] [∀ i, DecidableEq (J i)] [∀ i j, Fintype (V i j)]

theorem group_action (M : ∀ i j, Matrix (U i j) (V i j) ℂ) (v : (∀ z, flat V z) → ℂ) :
    across (fun i => across (M i)) *ᵥ (v ∘ (collect V).symm) =
      (across (fun z : Σ i, J i => M z.1 z.2) *ᵥ v) ∘ (collect U).symm := by
  rw [group_matrix,submatrix_mulVec_equiv,Equiv.symm_symm,Function.comp_assoc,
    Equiv.symm_comp_self,Function.comp_id]

omit [Fintype I] [∀ i, Fintype (J i)] [∀ i j, Fintype (V i j)] in
theorem updated (x : ∀ i, block V i) (i : I) (j : J i) (a : V i j) :
    (collect V).symm (Function.update x i (Function.update (x i) j a)) =
      Function.update ((collect V).symm x) ⟨i,j⟩ a := by
  funext z
  obtain ⟨u,b⟩ := z
  change Function.update x i (Function.update (x i) j a) u b = _
  by_cases h : u = i
  · subst u
    by_cases e : b = j
    · subst b; simp
    rw [Function.update_of_ne (show (⟨i,b⟩ : Σ i, J i) ≠ ⟨i,j⟩ by simp [e]),
      Function.update_self,Function.update_of_ne e]
    rfl
  rw [Function.update_of_ne (show (⟨u,b⟩ : Σ i, J i) ≠ ⟨i,j⟩ from fun t => h (congrArg Sigma.fst t)),
    Function.update_of_ne h]
  rfl

theorem group_axis (i : I) (j : J i) (M : Sq (V i j)) (v : (∀ z, flat V z) → ℂ) :
    axis i (axis j M) *ᵥ (v ∘ (collect V).symm) =
      (axis (⟨i,j⟩ : Σ i, J i) M *ᵥ v) ∘ (collect V).symm := by
  funext x
  rw [axis_action,Function.comp_apply,axis_action]
  change (axis j M *ᵥ (fun z => v ((collect V).symm (Function.update x i z)))) (x i) = _
  rw [axis_action]
  exact Finset.sum_congr rfl fun a _ => congrArg ((M (x i j) a) * ·) (congrArg v (updated x i j a))

end Holant.Layout.Strand
