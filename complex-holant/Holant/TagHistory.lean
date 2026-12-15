import Holant.RetagMove

/-!
# Avoiding discarded tags throughout a finite derivation

The history records every tag occurring in a list. A tag absent from the
current list but present in the history may never be used again.
-/

open Matrix
noncomputable section
namespace Holant
open Classical

variable {A B C I : Type} {k : Subfield ℂ} {Γ Δ Λ : Menu} {a : Bundle A} {b : Bundle B}
    {σ τ : Equiv.Perm ℕ} {m n : ℕ}

namespace Retag

private theorem outside (s : Finset ℕ) : ∃ n : ℕ, n ∉ s :=
  ⟨s.sup id + 1,fun h => Nat.not_succ_le_self _ (Finset.le_sup (f := id) h)⟩

/-- Move a given finite set away from obsolete tags, fixing all live ones. -/
theorem avoid (dead live next : Finset ℕ) (g : ∀ i ∈ dead, i ∉ live) :
    ∃ σ : Equiv.Perm ℕ, (∀ i ∈ live, σ i = i) ∧ (∀ i ∈ next, σ i ∉ dead) := by
  induction dead using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _,fun _ _ => rfl,by simp⟩
  | @insert a d ha ih =>
    obtain ⟨σ,l,f⟩ := ih (fun i h => g i (Finset.mem_insert_of_mem h))
    obtain ⟨z,u⟩ := outside (insert a d ∪ live ∪ next.image σ)
    simp only [Finset.mem_union,not_or] at u
    refine ⟨σ.trans (Equiv.swap a z),?_,?_⟩
    · intro i h
      rw [Equiv.trans_apply,l i h]
      exact Equiv.swap_apply_of_ne_of_ne
        (fun e => g a (Finset.mem_insert_self _ _) (e ▸ h)) (fun e => u.1.2 (e ▸ h))
    intro i h
    rw [Equiv.trans_apply]
    by_cases b : σ i = a
    · rw [b,Equiv.swap_apply_left]
      exact u.1.1
    have e : σ i ≠ z := fun w => u.2 (Finset.mem_image.mpr ⟨i,h,w⟩)
    rw [Equiv.swap_apply_of_ne_of_ne b e,Finset.mem_insert]
    exact not_or.mpr ⟨b,f i h⟩

theorem unused (Γ Δ : Menu) (past : Finset ℕ) :
    ∃ σ : Equiv.Perm ℕ, Menu.retag σ Γ = Γ ∧
      ∀ n ∈ past, Γ.fresh n → (Menu.retag σ Δ).fresh n := by
  obtain ⟨σ,l,f⟩ := avoid (past \ Γ.tags) Γ.tags Δ.tags
    (fun _ m => (Finset.mem_sdiff.mp m).2)
  refine ⟨σ,Menu.retag_eq l,?_⟩
  intro i h v
  rw [Menu.fresh_iff,Menu.mem_retag]
  intro b
  apply f _ b
  rw [σ.apply_symm_apply]
  exact Finset.mem_sdiff.mpr ⟨h,Menu.fresh_iff.mp v⟩

end Retag

inductive History (k : Subfield ℂ) (Λ : Menu) : Finset ℕ → Menu → Prop
  | start (h : Λ.over k) : History k Λ Λ.tags Λ
  | next {s Γ Δ} (h : History k Λ s Γ) (step : Move k Γ Δ) (v : Δ.over k)
      (fresh : ∀ i ∈ s, Γ.fresh i → Δ.fresh i) : History k Λ (s ∪ Δ.tags) Δ

def FreshReach (k : Subfield ℂ) (Λ Γ : Menu) := ∃ s, History k Λ s Γ

theorem FreshReach.reach (h : FreshReach k Λ Γ) : Reach k Λ Γ := by
  obtain ⟨s,t⟩ := h
  induction t with
  | start e => exact .start e
  | next _ step v _ ih => exact ih.next step v

theorem Reach.freshen (h : Reach k Λ Γ) :
    ∃ σ : Equiv.Perm ℕ, FreshReach k Λ (Menu.retag σ Γ) := by
  induction h with
  | start e =>
    refine ⟨Equiv.refl _,?_⟩
    rw [Menu.retag_eq (fun _ _ => rfl)]
    exact ⟨_,.start e⟩
  | @next Γ Δ _ step v ih =>
    obtain ⟨σ,s,u⟩ := ih
    obtain ⟨τ,l,t⟩ := Retag.unused (Menu.retag σ Γ) (Menu.retag σ Δ) s
    have q := (step.retag σ).retag τ
    rw [l] at q
    refine ⟨σ.trans τ,?_⟩
    rw [← Menu.retag_comp]
    exact ⟨_,u.next q (Menu.over_retag (Menu.over_retag v σ) τ) t⟩

end Holant
