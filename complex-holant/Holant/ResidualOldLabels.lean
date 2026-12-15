import Holant.ResidualCompression

/-!
# The old-label step of the bounded criterion

A test on a compressed spanning family supplies an invertible letter on
each block. These letters by themselves still have joint ranges spanning
the full direct sum. Consequently a single extra word suffices in each
subsequent test. The resulting bound is the larger of the total dimension
and the number of blocks plus one.
-/

namespace Holant.Residual
open Matrix
noncomputable section

variable {α I : Type*} {V : α → Type*} [∀ a, Fintype (V a)]
variable [∀ a, DecidableEq (V a)]

theorem GlobalRanges.nonzero [Fintype I] [∀ a, Nonempty (V a)] {F : I → Blocks V}
    (h : GlobalRanges F) (a : α) : ∃ i, F i a ≠ 0 := by
  by_contra! hz
  have he := (h.component a).isUnit.ne_zero
  exact he (by simp [gram, hz])

variable [Fintype α]

theorem GlobalRanges.of_units {F : I → Blocks V}
    (h : ∀ a, ∃ i, IsUnit (F i a)) : GlobalRanges F := by
  classical
  choose i hi using h
  apply eq_top_iff.mpr
  intro x _
  let y (a : α) : ∀ b, V b → ℂ :=
    Pi.single a ((F (i a) a)⁻¹ *ᵥ x a)
  have he (a : α) : act (F (i a)) (y a) = Pi.single a (x a) := by
    funext b
    change F (i a) b *ᵥ y a b = _
    by_cases hab : b = a
    · subst b
      have hu := (isUnit_iff_isUnit_det _).mp (hi a)
      rw [show y a = Pi.single a ((F (i a) a)⁻¹ *ᵥ x a) from rfl, Pi.single_eq_same, Pi.single_eq_same, mulVec_mulVec,
        mul_nonsing_inv _ hu, one_mulVec]
    · simp [y, Pi.single_eq_of_ne hab]
  have hx : x = ∑ a, act (F (i a)) (y a) := by
    simp only [he]
    funext b
    rw [Finset.sum_apply, Finset.sum_eq_single b]
    · rw [Pi.single_eq_same]
    · intro a _ hne
      exact Pi.single_eq_of_ne (Ne.symm hne) _
    · simp
  rw [hx]
  exact Submodule.sum_mem _ (fun a _ => Submodule.mem_iSup_of_mem (i a) ⟨y a, rfl⟩)

variable {S : Type} [Fintype S] [DecidableEq S]
variable {A X : S → Type} [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
variable [∀ a, Nonempty (V a)] {F : Words A X → Blocks V} {N : ℕ}

namespace BoundedTests
variable (h : BoundedTests F N)
include h

omit [Fintype α] in
theorem on_subset {t : Finset (Words A X)} (ht : t.card ≤ N)
    (hr : GlobalRanges (fun w : t => F w.val)) (a : α)
    {x : Words A X} (hx : x ∈ t) (hn : F x a ≠ 0) :
    IsUnit (F x a) ∧ ∀ y ∈ t, ∃ c : ℂ, F y a = c • F x a := by
  classical
  let : ∀ s, Fintype (Patterns t s) := fun _ => Fintype.ofFinite _
  let G (w : Words A (Patterns t)) := F (pull (identify t) w)
  have htest : ReversedTest G (adjoints G) :=
    h (Patterns t) (identify t) (identify_surjective t)
      (fun s => pattern_bound t s ht inferInstance)
  have hg : GlobalRanges G := by
    apply hr.transfer
    rintro _ ⟨w, rfl⟩
    exact ⟨shortened t w, rfl⟩
  have hp := htest.proportional hg a (i := shortened t ⟨x, hx⟩) hn
  exact ⟨hp.1, fun y hy => hp.2 (shortened t ⟨y, hy⟩)⟩

theorem anchors (hd : (∑ a, Fintype.card (V a)) ≤ N) (hr : GlobalRanges F) :
    ∃ r : α → Words A X, ∀ a, IsUnit (F (r a) a) := by
  obtain ⟨t, ht, hg⟩ := hr.small
  choose f hf using hg.nonzero
  exact ⟨fun a => (f a).val, fun a =>
    (h.on_subset (ht.trans hd) hg a (f a).property (hf a)).1⟩

theorem directions (hd : (∑ a, Fintype.card (V a)) ≤ N)
    (hs : Fintype.card α + 1 ≤ N) (hr : GlobalRanges F) :
    ∃ r : α → Words A X, ∀ a, IsUnit (F (r a) a) ∧
      ∀ x, ∃ c : ℂ, F x a = c • F (r a) a := by
  classical
  obtain ⟨r, hu⟩ := h.anchors hd hr
  refine ⟨r, fun a => ⟨hu a, fun x => ?_⟩⟩
  let t := insert x (Finset.univ.image r)
  have ht : t.card ≤ N :=
    (Finset.card_insert_le _ _).trans ((Nat.add_le_add_right Finset.card_image_le 1).trans
      (by rw [Finset.card_univ]; exact hs))
  have hm (b : α) : r b ∈ t := Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩)
  have hg : GlobalRanges (fun w : t => F w.val) :=
    GlobalRanges.of_units (fun b => ⟨⟨r b, hm b⟩, hu b⟩)
  exact (h.on_subset ht hg a (hm a) (hu a).ne_zero).2 x (Finset.mem_insert_self _ _)

/-- Pairwise form in the paper. Each comparison uses the common invertible
direction just constructed, so the two words do not need to be retained together. -/
theorem proportional (hd : (∑ a, Fintype.card (V a)) ≤ N)
    (hs : Fintype.card α + 1 ≤ N) (hr : GlobalRanges F) (a : α)
    {x : Words A X} (hx : F x a ≠ 0) :
    IsUnit (F x a) ∧ ∀ y, ∃ c : ℂ, F y a = c • F x a := by
  obtain ⟨r, hu⟩ := h.directions hd hs hr
  obtain ⟨c, hc⟩ := (hu a).2 x
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hx (hc.trans (zero_smul _ _))
  constructor
  · rw [hc, isUnit_iff_isUnit_det, det_smul]
    exact ((isUnit_iff_ne_zero.mpr hc0).pow _).mul ((isUnit_iff_isUnit_det _).mp (hu a).1)
  · intro y
    obtain ⟨b, hb⟩ := (hu a).2 y
    exact ⟨b / c, by rw [hb, hc, smul_smul, div_mul_cancel₀ _ hc0]⟩

end BoundedTests

theorem old_label_proportional {d : ℕ} (ht : BoundedTests F (d ^ 2 + 2))
    (hd : (∑ a, Fintype.card (V a)) ≤ d ^ 2) (hr : GlobalRanges F) (a : α)
    {x : Words A X} (hx : F x a ≠ 0) :
    IsUnit (F x a) ∧ ∀ y, ∃ c : ℂ, F y a = c • F x a := by
  have ha : Fintype.card α ≤ ∑ a, Fintype.card (V a) := by
    simpa using (Finset.sum_le_sum (s := Finset.univ)
      (f := fun _ : α => 1) (g := fun a => Fintype.card (V a))
      (fun _ _ => Fintype.card_pos))
  exact ht.proportional (by omega) (by omega) hr a hx

end
end Holant.Residual
