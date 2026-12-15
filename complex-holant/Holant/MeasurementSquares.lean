import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Signed quaternion blocks

For q positive, write 4q−1 as a sum of four squares. Negate precisely a,b,c,d
copies of the four rows among q repeated quaternion blocks. This gives exact
integer formulas for both the sum of all row sums and their squared norm.
-/

namespace Holant.Measurement
open Matrix

def quat (a b c d : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![a, -b, -c, -d; b, a, -d, c; c, d, a, -b; d, -c, b, a]

theorem quat_gram (a b c d : ℤ) :
    quat a b c d * (quat a b c d)ᵀ =
    (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, quat, Fin.sum_univ_succ] <;> ring

def rowSums {I : Type*} [Fintype I] (B : Matrix I I ℤ) : I → ℤ :=
  B *ᵥ (fun _ => 1)

theorem quat_sums (a b c d : ℤ) :
    rowSums (quat a b c d) = ![a - b - c - d, b + a - d + c, c + d + a - b, d - c + b + a] := by
  funext i
  fin_cases i <;>
    simp [rowSums, Matrix.mulVec, dotProduct, quat, Fin.sum_univ_succ] <;> ring

theorem quat_sums_total (a b c d : ℤ) :
    ∑ i, rowSums (quat a b c d) i = 4 * a := by
  rw [quat_sums]
  simp [Fin.sum_univ_succ]
  ring

theorem quat_sums_dot (a b c d : ℤ) :
    ∑ i, (![a, b, c, d] i) * rowSums (quat a b c d) i =
      a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  rw [quat_sums]
  simp [Fin.sum_univ_succ]
  ring

theorem quat_sums_sq (a b c d : ℤ) :
    ∑ i, (rowSums (quat a b c d) i) ^ 2 = 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  rw [quat_sums]
  simp [Fin.sum_univ_succ]
  ring

theorem quat_sums_odd {a b c d : ℤ} (h : Odd (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2))
    (i : Fin 4) : Odd (rowSums (quat a b c d) i) := by
  have ha := Int.even_mul_pred_self a
  have hb := Int.even_mul_pred_self b
  have hc := Int.even_mul_pred_self c
  have hd := Int.even_mul_pred_self d
  simp only [Int.even_iff, mul_sub, mul_one, ← pow_two] at ha hb hc hd
  rw [Int.odd_iff] at h
  rw [quat_sums]
  fin_cases i <;> simp [Int.odd_iff] <;> omega

/-- Sign choices on q positions with exactly k negative values. -/
theorem exists_signs {q k : ℕ} (h : k ≤ q) :
    ∃ e : Fin q → ℤ, (∀ t, e t = 1 ∨ e t = -1) ∧ ∑ t, e t = (q : ℤ) - 2 * k := by
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq
    (s := Finset.univ (α := Fin q)) (n := k) (by simpa using h)
  refine ⟨fun t => 1 - 2 * (if t ∈ s then 1 else 0), ?_, ?_⟩
  · intro t
    by_cases ht : t ∈ s <;> norm_num [ht]
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
    simp [hs]


section Copies
variable {D T : Type*} [Fintype D] [Fintype T] [DecidableEq T]

/-- Independently signed rows of diagonal copies, with row index listed first. -/
def signed (B : Matrix D D ℤ) (e : D → T → ℤ) : Matrix (D × T) (D × T) ℤ :=
  Matrix.of fun p q => if p.2 = q.2 then e p.1 p.2 * B p.1 q.1 else 0

theorem signed_rowSums (B : Matrix D D ℤ) (e : D → T → ℤ) (i : D) (t : T) :
    rowSums (signed B e) (i, t) = e i t * rowSums B i := by
  simp [rowSums, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, signed, Finset.mul_sum]

theorem signed_sum (B : Matrix D D ℤ) (e : D → T → ℤ) :
    ∑ p, rowSums (signed B e) p = ∑ i, (∑ t, e i t) * rowSums B i := by
  simp only [Fintype.sum_prod_type, signed_rowSums, Finset.sum_mul]

theorem signed_squares (B : Matrix D D ℤ) {e : D → T → ℤ}
    (he : ∀ i t, e i t = 1 ∨ e i t = -1) :
    ∑ p, (rowSums (signed B e) p) ^ 2 = Fintype.card T * ∑ i, (rowSums B i) ^ 2 := by
  have he' (i t) : (e i t) ^ 2 = 1 := by rcases he i t with h|h <;> norm_num [h]
  simp [Fintype.sum_prod_type, signed_rowSums, mul_pow, he', Finset.mul_sum]

theorem signed_gram_entry (B : Matrix D D ℤ) (e : D → T → ℤ) (i j : D) (t s : T) :
    (signed B e * (signed B e)ᵀ) (i, t) (j, s) =
      if t = s then e i t * e j s * (B * Bᵀ) i j else 0 := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, transpose_apply, signed, of_apply,
    ite_mul, zero_mul, Fintype.sum_ite_eq]
  by_cases h : t = s
  · subst s
    simp only [ite_true, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  · simp [h, Ne.symm h]

theorem signed_gram [DecidableEq D] {B : Matrix D D ℤ} {m : ℤ}
    (hb : B * Bᵀ = m • 1) {e : D → T → ℤ} (he : ∀ i t, e i t = 1 ∨ e i t = -1) :
    signed B e * (signed B e)ᵀ = m • 1 := by
  ext ⟨i, t⟩ ⟨j, s⟩
  rw [signed_gram_entry, hb]
  by_cases ht : t = s
  · subst s
    by_cases hi : i = j
    · subst j
      rcases he i t with h|h <;> simp [h]
    · simp [hi]
  · simp [ht]

end Copies

/-- The order of the matrix is exactly 4q. -/
abbrev Index (q : ℕ) := Fin 4 × Fin q

structure SignedFrame (q : ℕ) (B : Matrix (Index q) (Index q) ℤ) : Prop where
  gram : B * Bᵀ = (4 * (q : ℤ) - 1) • 1
  odd : ∀ i, Odd (rowSums B i)
  total : ∃ t : ℤ, ∑ i, rowSums B i = 2 + 4 * (q : ℤ) * t
  norm : ∑ i, (rowSums B i) ^ 2 = 4 * (q : ℤ) * (4 * q - 1)

theorem root_le {q x : ℕ} (h : x ^ 2 < 4 * q) : x ≤ q := by
  by_contra! h'
  have hb : (q + 1) ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left h' 2
  have hc : (4 : ℤ) * q ≤ (q + 1 : ℤ) ^ 2 := by nlinarith [sq_nonneg ((q : ℤ) - 1)]
  have he : 4 * q ≤ (q + 1) ^ 2 := by exact_mod_cast hc
  omega

theorem exists_signedFrame {q : ℕ} (hq : 0 < q) :
    ∃ B, SignedFrame q B := by
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares (4 * q - 1)
  have hz : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 + (d : ℤ) ^ 2 =
      4 * (q : ℤ) - 1 := by
    have hc := congrArg (fun n : ℕ => (n : ℤ)) h
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_sub (show 1 ≤ 4 * q by omega),
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hc
  let k := ![a, b, c, d]
  have hk (i : Fin 4) : k i ≤ q := by
    apply root_le
    fin_cases i <;> norm_num [k] <;> omega
  choose e he hs using fun i => exists_signs (hk i)
  let C := quat a b c d
  refine ⟨signed C e, ?_, ?_, ?_, ?_⟩
  · apply signed_gram _ he
    rw [show C = _ from rfl, quat_gram, hz]
  · rintro ⟨i, t⟩
    rw [signed_rowSums]
    have ho : Odd (rowSums C i) := by
      apply quat_sums_odd
      rw [hz, Int.odd_iff]
      omega
    rcases he i t with ht|ht
    · simpa only [ht, one_mul] using ho
    · simpa only [ht, neg_one_mul] using ho.neg
  · refine ⟨(a : ℤ) - 2, ?_⟩
    have hk' (i : Fin 4) : (k i : ℤ) = ![(a : ℤ), b, c, d] i := by
      fin_cases i <;> rfl
    simp only [signed_sum, hs, hk', sub_mul, Finset.sum_sub_distrib,
      mul_assoc, ← Finset.mul_sum, C, quat_sums_total, quat_sums_dot, hz]
    ring
  · rw [signed_squares C he, Fintype.card_fin, show C = _ from rfl, quat_sums_sq, hz]
    ring

end Holant.Measurement
