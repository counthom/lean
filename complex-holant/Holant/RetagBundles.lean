import Holant.Rules

/-! # Renumbering wire tags without changing any coordinates -/

open Matrix
noncomputable section
namespace Holant
open Classical

variable {A B C I : Type} {k : Subfield ℂ} {Γ Δ Λ : Menu} {a : Bundle A} {b : Bundle B}
    {σ τ : Equiv.Perm ℕ} {m n : ℕ}

namespace Bundle

theorem rename_comp (a : Bundle A) (f g : ℕ → ℕ) :
    (a.rename f).rename g = a.rename (g ∘ f) := by
  induction a <;> simp_all [rename]

theorem rename_dual (a : Bundle A) (f : ℕ → ℕ) :
    a.dual.rename f = (a.rename f).dual := by
  induction a <;> simp_all [rename,dual]

theorem rename_eq (a : Bundle A) (f : ℕ → ℕ) (h : ∀ i ∈ a.labels, f i = i) :
    a.rename f = a := by
  induction a with
  | empty => rfl
  | atom I n s => rw [rename,h _ (by simp [labels])]
  | pair a b ha hb =>
    rw [rename,ha (fun i m => h _ (Finset.mem_union_left _ m)),
      hb (fun i m => h _ (Finset.mem_union_right _ m))]

theorem rename_mem (a : Bundle A) (σ : Equiv.Perm ℕ) :
    n ∈ (a.rename σ).labels ↔ σ.symm n ∈ a.labels := by
  induction a with
  | empty => simp [rename,labels]
  | atom I m s => simp [rename,labels,Equiv.symm_apply_eq]
  | pair a b ha hb => simp only [rename,labels,Finset.mem_union,ha,hb]

theorem uses_retag (h : a.uses I n) (σ : Equiv.Perm ℕ) : (a.rename σ).uses I (σ n) := by
  induction a with
  | empty => exact h.elim
  | atom D m s => exact ⟨h.1,congrArg σ h.2⟩
  | pair a b ha hb => exact Or.imp ha hb h

theorem Perm.retag {e : A ≃ B} (h : Perm a b e) (σ : Equiv.Perm ℕ) :
    Perm (a.rename σ) (b.rename σ) e := by
  induction h with
  | refl => exact .refl _
  | comm => exact .comm _ _
  | assoc => exact .assoc _ _ _
  | unit => exact .unit _
  | symm _ ih => exact .symm ih
  | trans _ _ ih jh => exact .trans ih jh
  | prod _ _ ih jh => exact .prod ih jh

end Bundle

def Table.retag (σ : Equiv.Perm ℕ) (t : Table) := tab (t.slots.rename σ) t.val
def Menu.retag (σ : Equiv.Perm ℕ) (Γ : Menu) : Menu := Γ.map (Table.retag σ)
def Menu.tags (Γ : Menu) := Γ.toFinset.biUnion fun t => t.slots.labels

namespace Menu

theorem tag_iff : n ∈ tags Γ ↔ ∃ t ∈ Γ, n ∈ t.slots.labels := by simp [tags]

theorem fresh_iff : Γ.fresh n ↔ n ∉ tags Γ := by simp [fresh,tag_iff]

theorem mem_retag : n ∈ tags (retag σ Γ) ↔ σ.symm n ∈ tags Γ := by
  rw [tag_iff,tag_iff]
  constructor
  · rintro ⟨t,h,v⟩
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    exact ⟨u,hu,(u.slots.rename_mem σ).mp v⟩
  rintro ⟨t,h,v⟩
  exact ⟨Table.retag σ t,List.mem_map_of_mem h,(t.slots.rename_mem σ).mpr v⟩

theorem fresh_retag : (retag σ Γ).fresh n ↔ Γ.fresh (σ.symm n) := by
  rw [fresh_iff,mem_retag,fresh_iff]

theorem over_retag (h : Γ.over k) (σ : Equiv.Perm ℕ) : (retag σ Γ).over k := by
  intro t m
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp m
  exact h u hu

theorem retag_eq (h : ∀ i ∈ tags Γ, σ i = i) : retag σ Γ = Γ := by
  refine Eq.trans (b := Γ.map id) (List.map_congr_left ?_) (by simp)
  intro t m
  unfold Table.retag
  rw [Bundle.rename_eq _ _ (fun i z => h i (tag_iff.mpr ⟨t,m,z⟩))]
  rfl

theorem retag_comp (Γ : Menu) (σ τ : Equiv.Perm ℕ) :
    retag τ (retag σ Γ) = retag (σ.trans τ) Γ := by
  rw [retag,retag,retag,List.map_map]
  apply List.map_congr_left
  intro t _
  change tab ((t.slots.rename σ).rename τ) t.val = tab (t.slots.rename (σ.trans τ)) t.val
  rw [Bundle.rename_comp]
  rfl

end Menu
end Holant
