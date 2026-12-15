import Holant.ResidualProducts

/-!
# Compressing old label positions

A spanning family of subspaces in a finite-dimensional vector space has
a spanning subfamily of at most the dimension. Positions of each label
sort can then be identified by the tuple of symbols on a selected finite
list of words. The new positions are precisely the patterns that occur.
-/

namespace Holant.Residual
open Matrix
noncomputable section

theorem small_cover {I E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (W : I → Submodule ℂ E) (h : (⨆ i, W i) = ⊤) :
    ∃ t : Finset I, t.card ≤ Module.finrank ℂ E ∧ (⨆ i : t, W i.val) = ⊤ := by
  classical
  let S := ⋃ i, (W i : Set E)
  obtain ⟨B, hb, he, hi⟩ := exists_linearIndependent ℂ S
  have hex (b : B) : ∃ i, b.val ∈ W i := Set.mem_iUnion.mp (hb b.property)
  choose f hf using hex
  have : Finite B := hi.finite
  let : Fintype B := Fintype.ofFinite B
  let t := Finset.univ.image f
  refine ⟨t, ?_, ?_⟩
  · exact Finset.card_image_le.trans (by
      rw [Finset.card_univ]
      exact hi.fintype_card_le_finrank)
  · apply eq_top_iff.mpr
    rw [← h]
    refine le_trans (b := Submodule.span ℂ B) ?_ ?_
    · rw [he]
      apply iSup_le
      intro i v hv
      exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, hv⟩)
    · apply Submodule.span_le.mpr
      intro v hv
      let b : B := ⟨v, hv⟩
      have ht : f b ∈ t := Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
      exact Submodule.mem_iSup_of_mem (p := fun i : t => W i.val) ⟨f b, ht⟩ (hf b)

variable {α I J : Type*} {V : α → Type*} [∀ a, Fintype (V a)]

theorem GlobalRanges.transfer {F : I → Blocks V} {G : J → Blocks V} (h : GlobalRanges F)
    (he : Set.range F ⊆ Set.range G) : GlobalRanges G := by
  unfold GlobalRanges at h ⊢
  apply eq_top_iff.mpr
  rw [← h]
  apply iSup_le
  intro i
  obtain ⟨j, hj⟩ := he (Set.mem_range_self i)
  rw [← hj]
  exact le_iSup (fun j => LinearMap.range (act (G j))) j

theorem GlobalRanges.small [Fintype α] {F : I → Blocks V} (h : GlobalRanges F) :
    ∃ t : Finset I, t.card ≤ ∑ a, Fintype.card (V a) ∧
      GlobalRanges (fun i : t => F i.val) := by
  obtain ⟨t, ht, he⟩ := small_cover (fun i => LinearMap.range (act (F i))) h
  rw [Module.finrank_pi_fintype] at ht
  simp only [Module.finrank_pi] at ht
  exact ⟨t, ht, he⟩

/-- A word assigns a letter to every position in each sort. -/
abbrev Words {S : Type} (A X : S → Type) := ∀ s, X s → A s

variable {S : Type} {A X Y : S → Type}

def pull (ρ : ∀ s, X s → Y s) (w : Words A Y) : Words A X :=
  fun s p => w s (ρ s p)

def pattern (t : Finset (Words A X)) (s : S) (p : X s) : t → A s :=
  fun w => w.val s p

abbrev Patterns (t : Finset (Words A X)) (s : S) : Type :=
  Set.range (pattern t s)

def identify (t : Finset (Words A X)) (s : S) (p : X s) : Patterns t s :=
  ⟨pattern t s p, p, rfl⟩

theorem identify_surjective (t : Finset (Words A X)) (s : S) :
    Function.Surjective (identify t s) := by
  rintro ⟨_, p, rfl⟩
  exact ⟨p, rfl⟩

def shortened (t : Finset (Words A X)) (w : t) : Words A (Patterns t) :=
  fun _ x => x.val w

theorem pull_shortened (t : Finset (Words A X)) (w : t) :
    pull (identify t) (shortened t w) = w.val := rfl

theorem pattern_bound [∀ s, Fintype (A s)] (t : Finset (Words A X)) (s : S)
    [Fintype (Patterns t s)] {N : ℕ} (ht : t.card ≤ N) (ha : Nonempty (A s)) :
    Fintype.card (Patterns t s) ≤ Fintype.card (A s) ^ N := by
  classical
  calc
    _ ≤ Fintype.card (t → A s) := Fintype.card_le_of_injective Subtype.val
      Subtype.val_injective
    _ = Fintype.card (A s) ^ t.card := by rw [Fintype.card_fun, Fintype.card_coe]
    _ ≤ Fintype.card (A s) ^ N := Nat.pow_le_pow_right Fintype.card_pos ht

/-- Only sort-preserving identifications, surjective onto their retained
positions, are required. The bound is on the number of positions per sort. -/
def BoundedTests [Fintype S] [DecidableEq S] [∀ s, Fintype (A s)]
    [∀ a, DecidableEq (V a)] (F : Words A X → Blocks V) (N : ℕ) : Prop :=
  ∀ (Y : S → Type) [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
      (ρ : ∀ s, X s → Y s),
    (∀ s, Function.Surjective (ρ s)) →
    (∀ s, Fintype.card (Y s) ≤ Fintype.card (A s) ^ N) →
    ReversedTest (fun w : Words A Y => F (pull ρ w))
      (adjoints (fun w : Words A Y => F (pull ρ w)))

end
end Holant.Residual
