import Holant.ResidualScaling
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Realizing sector scalings by elements of a valued field

Use a common denominator only for the finitely many scalars under
consideration. No assumption on the full value group is needed.
-/

namespace Holant.Residual.Scaling
open Finset Classical
noncomputable section

variable {I H K : Type} [Field K] {O : ValuationSubring K}

theorem zprod {Γ : Type*} [CommGroupWithZero Γ] {x : Γ} (hx : x ≠ 0)
    (s : Finset I) (e : I → ℤ) :
    ∏ i ∈ s, x ^ e i = x ^ (∑ i ∈ s, e i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih => rw [prod_insert h, sum_insert h, ih, zpow_add₀ hx]

theorem pow_mem_iff (O : ValuationSubring K) {d : ℕ} (hd : 0 < d) {x : K} :
    x ∈ O ↔ O.valuation x ^ d ≤ 1 := by
  rw [← O.valuation_le_one_iff]
  exact ⟨fun h => pow_le_one₀ zero_le h, fun h =>
    le_of_not_gt fun hh => (not_lt.mpr h) (one_lt_pow₀ hh hd.ne')⟩

theorem remove_units (O : ValuationSubring K) {d : ℕ} (hd : 0 < d)
    [Fintype I] (t : I → O) (ht : ∀ i, IsUnit (t i)) {x : K}
    (h : x ^ d * ∏ i, (t i : K) ∈ O) : x ∈ O := by
  have he (i) := (O.valuation_eq_one_iff (t i)).mp (ht i)
  rw [← O.valuation_le_one_iff, map_mul, map_pow, map_prod] at h
  rw [pow_mem_iff O hd]
  simpa only [he, prod_const_one, mul_one] using h

/-- All values expressed as powers of one element, after clearing denominators. -/
structure Coordinates (O : ValuationSubring K) (π : K) (a : I → K) where
  pos : 0 < O.valuation π
  small : O.valuation π < 1
  den : ℕ
  positive : 0 < den
  weight : I → ℤ
  measured : ∀ i, O.valuation (a i) ^ den = O.valuation π ^ weight i

variable [Fintype I] {π : K} {a : I → K}

theorem coordinates (hp : 0 < O.valuation π) (hs : O.valuation π < 1)
    (h : ∀ i, ∃ (d : ℕ) (e : ℤ), 0 < d ∧ O.valuation (a i) ^ d = O.valuation π ^ e) :
    Nonempty (Coordinates O π a) := by
  choose d e hd he using h
  let D := ∏ i, d i
  have hv (i) : d i ∣ D := dvd_prod_of_mem _ (mem_univ i)
  choose c hc using hv
  refine ⟨hp, hs, D, prod_pos fun i _ => hd i, fun i => e i * (c i : ℤ), fun i => ?_⟩
  rw [hc i, pow_mul, he, zpow_mul, zpow_natCast]

namespace Coordinates

variable (q : Coordinates O π a)
include q

theorem product (n : I → ℕ) :
    (∏ i, a i ^ n i) ∈ O ↔ 0 ≤ ∑ i, (n i : ℤ) * q.weight i := by
  rw [pow_mem_iff O q.positive, map_prod, ← prod_pow, ← zpow_le_one_iff_right_of_lt_one₀ q.pos q.small,
    ← zprod q.pos.ne']
  apply Iff.of_eq
  congr 1
  apply prod_congr rfl
  intro i _
  rw [map_pow, ← pow_mul, Nat.mul_comm, pow_mul, q.measured, mul_comm, zpow_mul, zpow_natCast]

variable [Fintype H]

theorem integer_steps (b : I → H → ℤ)
    (hc : ∀ n, Balanced b n → (∏ i, a i ^ n i) ∈ O) :
    ∃ (d : ℕ) (y : H → ℤ), 0 < d ∧
      ∀ i, 0 ≤ (d : ℤ) * q.weight i + ∑ h, b i h * y h := by
  have hv (n) (hn : Balanced b n) : 0 ≤ ∑ i, (n i : ℚ) * (q.weight i : ℚ) := by
    exact_mod_cast (q.product n).mp (hc n hn)
  obtain ⟨z, hz⟩ := scale b (fun i => (q.weight i : ℚ)) hv
  obtain ⟨d, y, hd, he⟩ := clear_signed z
  refine ⟨d, y, hd, fun i => ?_⟩
  have hh : 0 ≤ (d : ℚ) * (q.weight i : ℚ) + ∑ h, (b i h : ℚ) * (y h : ℚ) := by
    have hh := mul_nonneg (Nat.cast_nonneg d) (hz i)
    rw [mul_add, mul_sum] at hh
    simp_rw [he, ← mul_assoc, mul_comm (↑(b i _) : ℚ) (d : ℚ), mul_assoc]
    exact hh
  exact_mod_cast hh

omit q [Fintype I] in
def shifted (b : I → H → ℤ) (a : I → K) (c : H → K) (i : I) :=
  a i * ∏ h, (c h) ^ b i h

omit [Fintype I] in
theorem realize (b : I → H → ℤ) {d : ℕ} (hd : 0 < d) (y : H → ℤ)
    (hy : ∀ i, 0 ≤ (d : ℤ) * q.weight i + ∑ h, b i h * y h)
    {t : K} (ht : t ^ (q.den * d) = π) (i : I) :
    shifted b a (fun h => t ^ (y h)) i ∈ O := by
  have he (h) : O.valuation ((t ^ y h) ^ b i h) ^ (q.den * d) =
      O.valuation π ^ (b i h * y h) := by
    rw [← map_pow, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← mul_assoc,
      show y h * b i h * ((q.den * d : ℕ) : ℤ) = ((q.den * d : ℕ) : ℤ) * (b i h * y h) by ring,
      zpow_mul, zpow_natCast, ht, map_zpow₀]
  rw [pow_mem_iff O (Nat.mul_pos q.positive hd), shifted, map_mul, mul_pow, map_prod, ← prod_pow]
  simp_rw [he]
  rw [zprod q.pos.ne', pow_mul, q.measured, ← zpow_natCast, ← zpow_mul,
    mul_comm (q.weight i), ← zpow_add₀ q.pos.ne', zpow_le_one_iff_right_of_lt_one₀ q.pos q.small]
  exact hy i

/-- A common root realizes all the sector scalars. -/
theorem integral [IsAlgClosed K] (b : I → H → ℤ)
    (hc : ∀ n, Balanced b n → (∏ i, a i ^ n i) ∈ O) :
    ∃ c : H → K, (∀ h, c h ≠ 0) ∧ ∀ i, shifted b a c i ∈ O := by
  obtain ⟨d, y, hd, hy⟩ := q.integer_steps b hc
  have hp := Nat.mul_pos q.positive hd
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq π hp
  have hn : t ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne'] at ht
    exact q.pos.ne' (by rw [← ht, map_zero])
  exact ⟨_, fun h => zpow_ne_zero _ hn, q.realize b hd y hy ht⟩

end Coordinates
end
end Holant.Residual.Scaling
