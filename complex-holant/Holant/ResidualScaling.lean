import Holant.ResidualLinearAlternative

/-!
# Sector scalings and simultaneous deletion of nonlive words

The same alternatives theorem gives both moves. For deletion give cost
zero to each live word and minus one to every other word. Every balanced
combination has total cost zero, so a single integral direction suffices.
-/

namespace Holant.Residual.Scaling
open Finset Classical
noncomputable section

variable {I H : Type} [Fintype I]

theorem clear_signed (a : I → ℚ) :
    ∃ (d : ℕ) (n : I → ℤ), 0 < d ∧ ∀ i, (n i : ℚ) = d * a i := by
  let d := ∏ i, (a i).den
  have hd (i) : (a i).den ∣ d := dvd_prod_of_mem _ (mem_univ i)
  choose c hc using hd
  refine ⟨d, fun i => (c i : ℤ) * (a i).num, prod_pos fun i _ => (a i).den_pos, fun i => ?_⟩
  have he := (div_eq_iff (Nat.cast_ne_zero.mpr (a i).den_ne_zero)).mp (a i).num_div_den
  rw [Int.cast_mul, Int.cast_natCast, he, hc, Nat.cast_mul]
  ring

theorem clear_positive (a : I → ℚ) (ha : ∀ i, 0 ≤ a i) :
    ∃ (d : ℕ) (n : I → ℕ), 0 < d ∧ ∀ i, (n i : ℚ) = d * a i := by
  obtain ⟨d, m, hd, he⟩ := clear_signed a
  refine ⟨d, fun i => (m i).toNat, hd, fun i => ?_⟩
  have hn : (0 : ℚ) ≤ m i := (he i).symm ▸ mul_nonneg (Nat.cast_nonneg d) (ha i)
  have hn' : 0 ≤ m i := by exact_mod_cast hn
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hn', he]

def Balanced (b : I → H → ℤ) (n : I → ℕ) : Prop :=
  ∀ h, ∑ i, (n i : ℤ) * b i h = 0

def Live (b : I → H → ℤ) (i : I) := ∃ n, Balanced b n ∧ 0 < n i

variable {b : I → H → ℤ} {n : I → ℕ}

theorem simultaneous (b : I → H → ℤ) :
    ∃ n, Balanced b n ∧ ∀ i, 0 < n i ↔ Live b i := by
  have he (i) : ∃ n, Balanced b n ∧ (Live b i → 0 < n i) := by
    by_cases h : Live b i
    · obtain ⟨n, hn, hi⟩ := h
      exact ⟨n, hn, fun _ => hi⟩
    · exact ⟨0, by simp [Balanced], fun h' => (h h').elim⟩
  choose m hm hp using he
  let n (j) := ∑ i, m i j
  have hn : Balanced b n := by
    intro h
    simp only [n, Nat.cast_sum, sum_mul]
    rw [sum_comm]
    exact sum_eq_zero fun i _ => hm i h
  refine ⟨n, hn, fun i => ⟨fun hi => ⟨n, hn, hi⟩, fun h => ?_⟩⟩
  exact lt_of_lt_of_le (hp i h)
    (single_le_sum (f := fun j => m j i) (fun _ _ => Nat.zero_le _) (mem_univ i))

variable [Fintype H]

/-- Test the sector inequalities just on integer multiplicities. -/
theorem scale (b : I → H → ℤ) (v : I → ℚ)
    (hc : ∀ n, Balanced b n → 0 ≤ ∑ i, (n i : ℚ) * v i) :
    ∃ z : H → ℚ, ∀ i, 0 ≤ v i + ∑ h, (b i h : ℚ) * z h := by
  apply alternatives v (fun h i => (b i h : ℚ))
  intro a ha he
  obtain ⟨d, m, hd, hm⟩ := clear_positive a ha
  have hb : Balanced b m := by
    intro h
    have hz : ∑ i, (m i : ℚ) * (b i h : ℚ) = 0 := by
      simp_rw [hm, mul_assoc]
      rw [← mul_sum, he, mul_zero]
    exact_mod_cast hz
  apply nonneg_of_mul_nonneg_right _ (Nat.cast_pos.mpr hd : (0 : ℚ) < d)
  simpa only [hm, mul_assoc, mul_sum] using hc m hb

/-- All live words have zero weight when every word has nonnegative weight. -/
theorem Live.weight {i : I} (h : Live b i) (z : H → ℤ)
    (hz : ∀ j, 0 ≤ ∑ a, b j a * z a) : ∑ a, b i a * z a = 0 := by
  obtain ⟨n, hn, hi⟩ := h
  have he : ∑ j, (n j : ℤ) * ∑ a, b j a * z a = 0 := by
    simp only [mul_sum, ← mul_assoc]
    rw [sum_comm]
    refine sum_eq_zero fun a _ => ?_
    rw [← sum_mul, hn a, zero_mul]
  have hw := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (Nat.cast_nonneg (n j)) (hz j))).mp
    he i (mem_univ i)
  exact (mul_eq_zero.mp hw).resolve_left (Nat.cast_ne_zero.mpr hi.ne')

/-- An integral one-parameter degeneration deleting exactly the nonlive words. -/
theorem deletion (b : I → H → ℤ) :
    ∃ z : H → ℤ, ∀ i, 0 ≤ ∑ h, b i h * z h ∧ ((∑ h, b i h * z h) = 0 ↔ Live b i) := by
  let v (i) : ℚ := if Live b i then 0 else -1
  have hc (n) (hn : Balanced b n) : 0 ≤ ∑ i, (n i : ℚ) * v i := by
    apply le_of_eq
    symm
    apply sum_eq_zero
    intro i _
    by_cases hi : 0 < n i
    · simp [v, show Live b i from ⟨n, hn, hi⟩]
    · simp [Nat.eq_zero_of_not_pos hi]
  obtain ⟨q, hq⟩ := scale b v hc
  obtain ⟨d, z, hd, hz⟩ := clear_signed q
  have he (i) : ((∑ h, b i h * z h : ℤ) : ℚ) = d * ∑ h, (b i h : ℚ) * q h := by
    simp only [Int.cast_sum, Int.cast_mul, hz, mul_sum]
    exact sum_congr rfl fun h _ => by ring
  have hw (i) : 0 ≤ ∑ h, b i h * z h := by
    have hv : v i ≤ 0 := by unfold v; split <;> norm_num
    have ht : 0 ≤ ∑ h, (b i h : ℚ) * q h := by linarith only [hv, hq i]
    have hn : (0 : ℚ) ≤ ((∑ h, b i h * z h : ℤ) : ℚ) := by
      rw [he]; exact mul_nonneg (Nat.cast_nonneg _) ht
    exact_mod_cast hn
  refine ⟨z, fun i => ⟨hw i, ?_, fun h => h.weight z hw⟩⟩
  intro hi
  by_contra hn
  have hp := hq i
  rw [show v i = -1 from ite_eq_right hn] at hp
  have ht : 0 < ∑ h, (b i h : ℚ) * q h := by linarith only [hp]
  have hj := mul_pos (Nat.cast_pos.mpr hd : (0 : ℚ) < d) ht
  rw [← he, hi, Int.cast_zero] at hj
  exact lt_irrefl _ hj

end
end Holant.Residual.Scaling
