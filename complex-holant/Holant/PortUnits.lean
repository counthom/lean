import Holant.SplitFactors

/-!
# A common dimension weight for programs and graphs

A line costs zero. Two smaller positive dimensions together cost
strictly less than their parent. Decomposing a space into sectors
cannot increase the sum of the weights.
-/

namespace Holant.Tower.Diagram

variable {m n : ℕ}

def units (n : ℕ) := 2 ^ (n - 1) - 1

theorem units_mono (h : m ≤ n) : units m ≤ units n :=
  Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right h _)) _

theorem units_step (h : 1 ≤ n) : units (n + 1) = 2 * units n + 1 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [units, Nat.add_sub_cancel, Nat.add_sub_cancel_left]
  rw [pow_add]
  have z : 0 < 2 ^ n := by positivity
  omega

theorem units_rank (n : ℕ) : n ≤ units n + 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : 1 ≤ n
    · rw [units_step h]
      omega
    have e : n = 0 := by omega
    subst n
    decide

theorem units_pow (n : ℕ) : n ≤ 2 ^ units n :=
  (units_rank n).trans (Nat.lt_two_pow_self (n := units n))

theorem units_square (n : ℕ) : n ^ 2 ≤ 4 ^ units n := by
  apply (Nat.pow_le_pow_left (units_pow n) 2).trans
  rw [← pow_mul, mul_comm, pow_mul]
  exact le_rfl

theorem units_pos (h : 1 < n) : 0 < units n := by have := units_rank n; omega

theorem units_split (hm : 0 < m) (hmn : m < n) {r : ℕ} (hr : r < n) :
    units m + units r < units n := by
  have a : units m ≤ units (n - 1) := units_mono (by omega)
  have b : units r ≤ units (n - 1) := units_mono (by omega)
  conv_rhs => rw [show n = n - 1 + 1 by omega,units_step (by omega)]
  omega

theorem units_add (m n : ℕ) : units m + units n ≤ units (m + n) := by
  by_cases a : 0 < m
  · by_cases b : 0 < n
    · exact (units_split a (by omega) (by omega)).le
    rw [show n = 0 by omega]
    simp [units]
  rw [show m = 0 by omega]
  simp [units]

theorem units_sum {I : Type} (f : I → ℕ) (s : Finset I) :
    (∑ i ∈ s, units (f i)) ≤ units (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (Nat.add_le_add_left ih _).trans (units_add _ _)

end Holant.Tower.Diagram
