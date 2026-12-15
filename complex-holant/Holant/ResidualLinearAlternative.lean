import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear alternatives for rational sector scalings

Eliminate coordinates one by one. Every auxiliary inequality is an
explicit nonnegative combination of the original rows. This works over
the rationals directly, including zero rows and empty systems.
-/

namespace Holant.Residual.Scaling
open Finset Classical
noncomputable section

variable {I H J : Type}

theorem between (L U : Finset J) (l u : J → ℚ)
    (h : ∀ i ∈ L, ∀ j ∈ U, l i ≤ u j) :
    ∃ t : ℚ, (∀ i ∈ L, l i ≤ t) ∧ (∀ j ∈ U, t ≤ u j) := by
  by_cases hl : L.Nonempty
  · obtain ⟨i, hi, he⟩ := L.exists_max_image l hl
    exact ⟨l i, he, h i hi⟩
  rw [Finset.not_nonempty_iff_eq_empty.mp hl]
  by_cases hu : U.Nonempty
  · obtain ⟨i, hi, he⟩ := U.exists_min_image u hu
    exact ⟨u i, by simp, he⟩
  exact ⟨0, by simp, by simp [not_nonempty_iff_eq_empty.mp hu]⟩

theorem one_coordinate (F : Finset J) (c d : J → ℚ)
    (hz : ∀ i ∈ F, d i = 0 → 0 ≤ c i)
    (hp : ∀ i ∈ F, ∀ j ∈ F, 0 < d i → d j < 0 → 0 ≤ (-d j) * c i + d i * c j) :
    ∃ t : ℚ, ∀ i ∈ F, 0 ≤ c i + d i * t := by
  let L := F.filter fun i => 0 < d i
  let U := F.filter fun j => d j < 0
  have he (i) (hi : i ∈ L) (j) (hj : j ∈ U) : -c i / d i ≤ c j / -d j := by
    obtain ⟨hif, hid⟩ := mem_filter.mp hi
    obtain ⟨hjf, hjd⟩ := mem_filter.mp hj
    rw [div_le_div_iff₀ hid (neg_pos.mpr hjd)]
    linarith only [hp i hif j hjf hid hjd]
  obtain ⟨t, hl, hu⟩ := between L U _ _ he
  refine ⟨t, fun i hi => ?_⟩
  rcases lt_trichotomy (d i) 0 with hn | h | hh
  · have hb := (le_div_iff₀ (neg_pos.mpr hn)).mp (hu i (mem_filter.mpr ⟨hi, hn⟩))
    linarith only [hb]
  · simpa only [h, zero_mul, add_zero] using hz i hi h
  · have hb := (div_le_iff₀ hh).mp (hl i (mem_filter.mpr ⟨hi, hh⟩))
    linarith only [hb]

variable [Fintype I]

def mix (v a : I → ℚ) : ℚ := ∑ i, a i * v i

def combine (x y : ℚ) (a b : I → ℚ) (i : I) := x * a i + y * b i

theorem mix_combine (v a b : I → ℚ) (x y : ℚ) :
    mix v (combine x y a b) = x * mix v a + y * mix v b := by
  simp only [mix, combine, add_mul, mul_assoc, sum_add_distrib, mul_sum]

def row (v : I → ℚ) (b : H → I → ℚ) (s : Finset H) (z : H → ℚ) (a : I → ℚ) :=
  mix v a + ∑ h ∈ s, mix (b h) a * z h

theorem row_combine (v : I → ℚ) (b : H → I → ℚ) (s : Finset H) (z : H → ℚ)
    (a a' : I → ℚ) (x y : ℚ) :
    row v b s z (combine x y a a') = x * row v b s z a + y * row v b s z a' := by
  simp only [row, mix_combine, add_mul, mul_assoc, sum_add_distrib, mul_add, mul_sum]
  ring

theorem eliminate (v : I → ℚ) (b : H → I → ℚ)
    (hc : ∀ a, (∀ i, 0 ≤ a i) → (∀ h, mix (b h) a = 0) → 0 ≤ mix v a)
    (s : Finset H) (F : Finset (I → ℚ))
    (hf : ∀ a ∈ F, ∀ i, 0 ≤ a i)
    (hb : ∀ a ∈ F, ∀ h ∉ s, mix (b h) a = 0) :
    ∃ z, ∀ a ∈ F, 0 ≤ row v b s z a := by
  induction s using Finset.induction_on generalizing F with
  | empty =>
    refine ⟨0, fun a ha => ?_⟩
    simpa [row] using hc a (hf a ha) (fun h => hb a ha h (notMem_empty _))
  | @insert x s hx ih =>
    let d := mix (b x)
    let pair := (F ×ˢ F).filter fun q => 0 < d q.1 ∧ d q.2 < 0
    let join := fun q : (I → ℚ) × (I → ℚ) => combine (-d q.2) (d q.1) q.1 q.2
    let G := (F.filter fun a => d a = 0) ∪ pair.image join
    have hg (a) (ha : a ∈ G) (i) : 0 ≤ a i := by
      rcases mem_union.mp ha with h | h
      · exact hf a (mem_filter.mp h).1 i
      obtain ⟨q, hq, rfl⟩ := mem_image.mp h
      obtain ⟨hq, h1, h2⟩ := mem_filter.mp hq
      obtain ⟨hf1, hf2⟩ := mem_product.mp hq
      exact add_nonneg (mul_nonneg (neg_nonneg.mpr h2.le) (hf _ hf1 i))
        (mul_nonneg h1.le (hf _ hf2 i))
    have hz (a) (ha : a ∈ G) (h) (hh : h ∉ s) : mix (b h) a = 0 := by
      rcases mem_union.mp ha with he | he
      · obtain ⟨ha', ha0⟩ := mem_filter.mp he
        by_cases he : h = x
        · subst h; exact ha0
        · exact hb _ ha' h (by simp [he, hh])
      obtain ⟨q, hq, rfl⟩ := mem_image.mp he
      obtain ⟨hf1, hf2⟩ := mem_product.mp (mem_filter.mp hq).1
      rw [show join q = _ from rfl, mix_combine]
      by_cases he : h = x
      · subst h
        change -d q.2 * d q.1 + d q.1 * d q.2 = 0
        ring
      have hn : h ∉ insert x s := by simp [hh, he]
      rw [hb _ hf1 _ hn, hb _ hf2 _ hn, mul_zero, mul_zero, add_zero]
    obtain ⟨z, he⟩ := ih G hg hz
    have h0 (a) (ha : a ∈ F) (hd : d a = 0) : 0 ≤ row v b s z a :=
      he _ (mem_union_left _ (mem_filter.mpr ⟨ha, hd⟩))
    have hp (a) (ha : a ∈ F) (a') (ha' : a' ∈ F) (hd : 0 < d a) (hd' : d a' < 0) :
        0 ≤ -d a' * row v b s z a + d a * row v b s z a' := by
      rw [← row_combine]
      exact he _ (mem_union_right _ (mem_image.mpr
        ⟨(a,a'), mem_filter.mpr ⟨mem_product.mpr ⟨ha,ha'⟩,hd,hd'⟩,rfl⟩))
    obtain ⟨t, ht⟩ := one_coordinate F (row v b s z) d h0 hp
    refine ⟨Function.update z x t, fun a ha => ?_⟩
    have hu : ∑ h ∈ s, mix (b h) a * Function.update z x t h =
        ∑ h ∈ s, mix (b h) a * z h := by
      refine sum_congr rfl fun h hh => ?_
      rw [Function.update_of_ne (show h ≠ x from fun he => hx (he ▸ hh))]
    rw [row, sum_insert hx, hu, Function.update_self, add_comm (mix (b x) a * t), ← add_assoc]
    exact ht a ha

variable [Fintype H]

/-- Rational sufficiency in the theorem of linear alternatives. -/
theorem alternatives (v : I → ℚ) (b : H → I → ℚ)
    (hc : ∀ a : I → ℚ, (∀ i, 0 ≤ a i) → (∀ h, ∑ i, a i * b h i = 0) → 0 ≤ ∑ i, a i * v i) :
    ∃ z : H → ℚ, ∀ i, 0 ≤ v i + ∑ h, b h i * z h := by
  let e (i j : I) : ℚ := if i = j then 1 else 0
  have hf (a) (ha : a ∈ univ.image e) (i) : 0 ≤ a i := by
    obtain ⟨j, _, rfl⟩ := mem_image.mp ha
    by_cases hj : j = i <;> simp [e, hj]
  obtain ⟨z, hz⟩ := eliminate v b hc univ _ hf (by simp)
  have he (i) (v : I → ℚ) : mix v (e i) = v i := by
    simp [mix, e, ite_mul]
  refine ⟨z, fun i => ?_⟩
  simpa only [row, he] using hz (e i) (mem_image_of_mem e (mem_univ i))

end
end Holant.Residual.Scaling
