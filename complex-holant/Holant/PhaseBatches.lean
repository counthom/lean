import Holant.PhaseDickson

/-! # Partitioning the actual vertices into balanced batches -/

noncomputable section
namespace Holant.Measurement.Batch
open Classical Finset

variable {K X H : Type} [Fintype K]

variable [AddCommGroup H] (v : K → H)

def Small (B : ℕ) {X : Type} (t : X → K) (s : Finset X) : Prop :=
  s.card ≤ B ∧ ∑ x ∈ s, v (t x) = 0

def Bounded (B : ℕ) : Prop := ∀ {X : Type} (t : X → K) (s : Finset X),
  (∑ x ∈ s, v (t x)) = 0 → s.Nonempty → ∃ u ⊆ s, u.Nonempty ∧ Small v B t u

theorem bounded : ∃ B, Bounded v B := by
  obtain ⟨B,h⟩ := finite_minima (fun m => m ≠ 0 ∧ (∑ k, m k • v k) = 0)
  refine ⟨B,fun t s he hn => ?_⟩
  obtain ⟨m,hm,⟨hz,hs⟩,hb⟩ := h (counts t s) ⟨(counts_ne t).mpr hn,(balance_counts t v s).trans he⟩
  obtain ⟨u,hu,rfl⟩ := realize t hm
  rw [counts_total] at hb
  exact ⟨u,hu,(counts_ne t).mp hz,hb,(balance_counts t v u).symm.trans hs⟩

variable {v} [DecidableEq X] (t : X → K) {B : ℕ}

omit [Fintype K] in
theorem partition (h : Bounded v B) (s : Finset X) (he : ∑ x ∈ s, v (t x) = 0) :
    ∃ a : X → Finset X, ∀ x ∈ s,
      x ∈ a x ∧ a x ⊆ s ∧ Small v B t (a x) ∧ ∀ y ∈ a x, a y = a x := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · exact ⟨fun _ => ∅,by simp⟩
  obtain ⟨u,hu,hne,hb⟩ := h t s he hs
  have ht : ∑ x ∈ s \ u, v (t x) = 0 := by
    have hg := sum_sdiff hu (f := fun x => v (t x))
    rwa [hb.2,add_zero,he] at hg
  have lt : (s \ u).card < s.card := by
    rw [card_sdiff_of_subset hu]
    exact Nat.sub_lt ((card_pos.mpr hne).trans_le (card_le_card hu)) (card_pos.mpr hne)
  obtain ⟨a,ha⟩ := partition h (s \ u) ht
  refine ⟨fun x => if x ∈ u then u else a x,fun x hx => ?_⟩
  dsimp only
  by_cases e : x ∈ u
  · rw [ite_eq_left e]
    exact ⟨e,hu,hb,fun y hy => ite_eq_left hy⟩
  rw [ite_eq_right e]
  obtain ⟨ax,hx,hb,hy⟩ := ha x (mem_sdiff.mpr ⟨hx,e⟩)
  exact ⟨ax,hx.trans sdiff_subset,hb,fun y h => (ite_eq_right (mem_sdiff.mp (hx h)).2).trans (hy y h)⟩
termination_by s.card

omit [Fintype K] in
theorem batches [Fintype X] (h : Bounded v B) (he : ∑ x, v (t x) = 0) :
    ∃ a : X → Finset X, ∀ y, Small v B t (univ.filter (fun x => a x = a y)) := by
  obtain ⟨a,ha⟩ := partition t h univ he
  refine ⟨a,fun y => ?_⟩
  have he : univ.filter (fun x => a x = a y) = a y := by
    ext x
    rw [mem_filter,and_iff_right (mem_univ _)]
    exact ⟨fun e => e ▸ (ha x (mem_univ _)).1,(ha y (mem_univ _)).2.2.2 x⟩
  rw [he]
  exact (ha y (mem_univ _)).2.2.1

end Holant.Measurement.Batch
