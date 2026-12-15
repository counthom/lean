import Holant.PhaseTyped
import Mathlib.Order.WellQuasiOrder

/-!
# Uniform small batches by Dickson's lemma

Instead of triangulating a rational cone, take minimal nonzero
populations with zero total profile. There are finitely many of them.
The bound is existential, as needed for a fixed alphabet of profiles.
-/

noncomputable section
namespace Holant.Measurement.Batch
open Classical Finset

variable {K X H : Type} [Fintype K]

theorem finite_minima (P : (K → ℕ) → Prop) :
    ∃ B : ℕ, ∀ m, P m → ∃ n ≤ m, P n ∧ (∑ i, n i) ≤ B := by
  let S := {n : K → ℕ | P n ∧ ∀ j, P j → j ≤ n → j = n}
  have ha : IsAntichain (· ≤ ·) S := by
    intro x hx y hy hn hl
    exact hn (hy.2 _ hx.1 hl)
  have hf := WellQuasiOrderedLE.finite_of_isAntichain ha
  obtain ⟨B,hB⟩ := (hf.image (fun z => ∑ i, z i)).bddAbove
  refine ⟨B,fun m hm => ?_⟩
  let T := {n | P n ∧ n ≤ m}
  obtain ⟨n,⟨hn,he⟩,hu⟩ := wellFounded_lt.has_min T ⟨m,hm,le_rfl⟩
  have hs : n ∈ S := by
    refine ⟨hn,fun j hj h => ?_⟩
    exact h.eq_or_lt.resolve_right (hu j ⟨hj,h.trans he⟩)
  exact ⟨n,he,hn,hB (Set.mem_image_of_mem _ hs)⟩

variable [DecidableEq K] (t : X → K)

def counts (s : Finset X) (k : K) := (s.filter (fun x => t x = k)).card

theorem counts_total (s : Finset X) : ∑ k, counts t s k = s.card := by
  simpa only [counts,mem_univ,filter_true_of_mem (fun _ _ => trivial)] using
    sum_card_fiberwise_eq_card_filter s univ t

omit [Fintype K] in
theorem counts_ne {s : Finset X} : counts t s ≠ 0 ↔ s.Nonempty := by
  constructor
  · intro hn
    by_contra! h
    exact hn (by ext; simp [counts,h])
  · rintro ⟨x,hx⟩ he
    have hu : 0 < counts t s (t x) := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
    exact (ne_of_gt hu) (congrFun he _)

theorem realize {s : Finset X} {m : K → ℕ} (hm : m ≤ counts t s) :
    ∃ u ⊆ s, counts t u = m := by
  choose f hs hc using fun k => le_card_iff_exists_subset_card.mp (hm k)
  refine ⟨univ.biUnion f,?_,?_⟩
  · intro x hx
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp (hs k hk)).1
  funext k
  have he : (univ.biUnion f).filter (fun x => t x = k) = f k := by
    ext x
    constructor
    · intro h
      obtain ⟨hh,rfl⟩ := mem_filter.mp h
      obtain ⟨l,_,hl⟩ := mem_biUnion.mp hh
      rw [(mem_filter.mp (hs l hl)).2]
      exact hl
    intro h
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨k,mem_univ _,h⟩,(mem_filter.mp (hs k h)).2⟩
  exact (congrArg Finset.card he).trans (hc k)

variable [AddCommMonoid H] (v : K → H)

theorem balance_counts (s : Finset X) :
    (∑ k, counts t s k • v k) = ∑ x ∈ s, v (t x) := by
  refine Eq.trans ?_ (sum_fiberwise s t (fun x => v (t x)))
  apply sum_congr rfl
  intro k _
  rw [counts,← sum_const]
  exact sum_congr rfl fun x hx => congrArg v (mem_filter.mp hx).2.symm

end Holant.Measurement.Batch
