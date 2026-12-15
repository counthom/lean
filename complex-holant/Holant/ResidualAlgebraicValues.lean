import Holant.ResidualScaleValues
import Mathlib.RingTheory.Localization.Integral

/-!
# Rational values on algebraic scalars

An integer polynomial annihilating a nonzero scalar has two terms of
the same maximal valuation. The integer coefficients have values that
are powers of the residue characteristic. This gives exactly the
common-denominator data used in sector scaling.
-/

namespace Holant.Residual.Scaling
open Finset Classical Polynomial IsLocalRing
noncomputable section

variable {K I H : Type} [Field K] (O : ValuationSubring K) {p : ℕ}
  [CharP (ResidueField O) p]

theorem nat_unit {m : ℕ} (hm : ¬ p ∣ m) : O.valuation (m : K) = 1 := by
  have he : IsUnit (m : O) := by
    rw [← residue_ne_zero_iff_isUnit, map_natCast, Ne, CharP.cast_eq_zero_iff _ p]
    exact hm
  have hh := (O.valuation_eq_one_iff _).mp he
  rwa [← map_natCast O.subtype]

theorem small_prime (p : ℕ) [CharP (ResidueField O) p] : O.valuation (p : K) < 1 := by
  have hn : ¬IsUnit (p : O) := by
    rw [← residue_ne_zero_iff_isUnit, map_natCast, CharP.cast_eq_zero _ p]
    simp
  rw [← map_natCast O.subtype]
  exact lt_of_le_of_ne (O.valuation_le_one (p : O)) (fun h => hn ((O.valuation_eq_one_iff _).mpr h))

theorem nat_value (hp : p.Prime) {m : ℕ} (hm : 0 < m) :
    ∃ k : ℕ, O.valuation (m : K) = O.valuation (p : K) ^ k := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : p ∣ m
    · obtain ⟨k, he⟩ := ih (m / p) (Nat.div_lt_self hm hp.one_lt)
        (Nat.div_pos (Nat.le_of_dvd hm h) hp.pos)
      exact ⟨k + 1, by rw [← Nat.mul_div_cancel' h, Nat.cast_mul, map_mul, he, pow_succ']⟩
    · exact ⟨0, by rw [nat_unit O h, pow_zero]⟩

theorem int_value (hp : p.Prime) {m : ℤ} (hm : m ≠ 0) :
    ∃ k : ℕ, O.valuation (m : K) = O.valuation (p : K) ^ k := by
  obtain ⟨k, he⟩ := nat_value O hp (Int.natAbs_pos.mpr hm)
  refine ⟨k, ?_⟩
  rw [← Int.cast_natCast, Int.natCast_natAbs] at he
  rcases le_total 0 m with h | h
  · rwa [abs_of_nonneg h] at he
  · rwa [abs_of_nonpos h, Int.cast_neg, Valuation.map_neg] at he

theorem repeated_value (s : Finset ℕ) (f : ℕ → K) (hn : s.Nonempty)
    (hf : ∀ i ∈ s, f i ≠ 0) (hz : ∑ i ∈ s, f i = 0) :
    ∃ i ∈ s, ∃ j ∈ s, i < j ∧ O.valuation (f i) = O.valuation (f j) := by
  obtain ⟨i, hi, hmax⟩ := s.exists_max_image (fun j => O.valuation (f j)) hn
  have he : ∃ j ∈ s \ {i}, O.valuation (f j) = O.valuation (f i) := by
    by_contra! h
    have hu := O.valuation.map_sum_eq_of_lt (f := f) hi (fun j hj =>
      lt_of_le_of_ne (hmax _ (mem_sdiff.mp hj).1) (h j hj))
    rw [hz, map_zero] at hu
    exact (O.valuation.ne_zero_iff.mpr (hf i hi)) hu.symm
  obtain ⟨j, hj, he⟩ := he
  obtain ⟨hj, hn⟩ := mem_sdiff.mp hj
  rcases lt_or_gt_of_ne (show j ≠ i by simpa using hn) with h | h
  · exact ⟨j, hj, i, hi, h, he⟩
  · exact ⟨i, hi, j, hj, h, he.symm⟩

variable [CharZero K]

omit [CharP (ResidueField O) p] in
theorem prime_pos (hp : p.Prime) : 0 < O.valuation (p : K) :=
  O.valuation.pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)

theorem measured (hp : p.Prime) {x : K} (hx : x ≠ 0) (ha : IsAlgebraic ℚ x) :
    ∃ (d : ℕ) (e : ℤ), 0 < d ∧ O.valuation x ^ d = O.valuation (p : K) ^ e := by
  obtain ⟨P, hn, hz⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr ha
  rw [aeval_def, eval₂_def, Polynomial.sum_def] at hz
  let f (i) := (P.coeff i : K) * x ^ i
  have hf (i) (hi : i ∈ P.support) : f i ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr (mem_support_iff.mp hi)) (pow_ne_zero _ hx)
  obtain ⟨i, hi, j, hj, hij, he⟩ :=
    repeated_value O P.support f (support_nonempty.mpr hn) hf hz
  obtain ⟨a, ha⟩ := int_value O hp (mem_support_iff.mp hi)
  obtain ⟨b, hb⟩ := int_value O hp (mem_support_iff.mp hj)
  have hpx := O.valuation.ne_zero_iff.mpr hx
  have hpp := (prime_pos O hp).ne'
  simp only [f, map_mul, map_pow, ha, hb] at he
  refine ⟨j - i, (a : ℤ) - b, Nat.sub_pos_of_lt hij, ?_⟩
  rw [pow_sub₀ _ hpx hij.le, ← div_eq_mul_inv, zpow_sub₀ hpp, zpow_natCast, zpow_natCast,
    div_eq_div_iff (pow_ne_zero _ hpx) (pow_ne_zero _ hpp), mul_comm]
  exact he.symm

variable [Fintype I] [Fintype H] [IsAlgClosed K]

theorem algebraic_scaling (hp : p.Prime) (a : I → K) (b : I → H → ℤ)
    (hn : ∀ i, a i ≠ 0) (ha : ∀ i, IsAlgebraic ℚ (a i))
    (hc : ∀ n, Balanced b n → (∏ i, a i ^ n i) ∈ O) :
    ∃ c : H → K, (∀ h, c h ≠ 0) ∧ ∀ i, Coordinates.shifted b a c i ∈ O := by
  obtain ⟨q⟩ := coordinates (a := a) (prime_pos O hp) (small_prime O p)
    (fun i => measured O hp (hn i) (ha i))
  exact q.integral b hc

end
end Holant.Residual.Scaling
