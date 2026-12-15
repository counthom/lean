import Holant.MeasurementDifferences
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Power readouts of block rank one

Restricting a classical absolute-value test to two rows gives the overlap
law below. Squaring preserves this law, so power readings become traces
on the doubled space. The identity test makes this doubled matrix unipotent
after normalization. Every tester is then bounded on all powers.
-/

namespace Holant.Measurement
open Matrix
open scoped Kronecker
noncomputable section

/-- Two rows of a Hankel matrix that overlap at any column are proportional
on all columns. It suffices to compare one row with the row indexed by 0. -/
def Overlap (f : ℕ → ℂ) : Prop :=
  ∀ i j k, f i ≠ 0 → f (i + k) ≠ 0 → f (i + k) * f j = f i * f (j + k)

namespace Overlap
variable {f : ℕ → ℂ} (h : Overlap f)
include h

theorem subsequence (m : ℕ) : Overlap (fun n => f (m * n)) := by
  intro i j k
  simp only [Nat.mul_add]
  exact h _ _ _

theorem rescale (c : ℂ) : Overlap (fun n => c ^ n * f n) := by
  intro i j k hi hk
  have he := h i j k (right_ne_zero_of_mul hi) (right_ne_zero_of_mul hk)
  simp only [pow_add]
  calc
    _ = c ^ i * c ^ j * c ^ k * (f (i + k) * f j) := by ring
    _ = _ := by rw [he]; ring

theorem constant (h₀ : f 0 ≠ 0) (h₁ : f 1 = f 0) (n : ℕ) : f n = f 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he := h 0 n 1 h₀ (by simpa only [zero_add, h₁] using h₀)
    rw [zero_add, h₁] at he
    exact (mul_left_cancel₀ h₀ he).symm.trans ih

end Overlap

variable {D : Type*} [Fintype D] [DecidableEq D]
variable {A T : Matrix D D ℂ}

/-- Squared absolute value of a tester on a power. -/
def powerGram (T A : Matrix D D ℂ) (n : ℕ) : ℂ :=
  (T * A ^ n).trace * star (T * A ^ n).trace

theorem powerGram_ne_zero {n : ℕ} :
    powerGram T A n ≠ 0 ↔ (T * A ^ n).trace ≠ 0 := by
  simp [powerGram]

theorem norm_powerGram (n : ℕ) :
    ‖powerGram T A n‖ = ‖(T * A ^ n).trace‖ ^ 2 := by
  rw [powerGram, norm_mul, norm_star, sq]

theorem overlap_power (h : Overlap (powerGram T A)) (m : ℕ) :
    Overlap (powerGram T (A ^ m)) := by
  unfold powerGram at h ⊢
  simpa only [pow_mul] using h.subsequence m

theorem overlap_scale (h : Overlap (powerGram T A)) (c : ℂ) :
    Overlap (powerGram T (c • A)) := by
  have he : powerGram T (c • A) = fun n => (c * star c) ^ n * powerGram T A n := by
    funext n
    rw [powerGram, smul_pow, Matrix.mul_smul, trace_smul, smul_eq_mul, star_mul, star_pow,
      powerGram, mul_pow]
    ring
  rw [he]
  exact h.rescale _

def doubleMatrix (A : Matrix D D ℂ) := A ⊗ₖ Aᴴ

theorem double_power (A : Matrix D D ℂ) (n : ℕ) : doubleMatrix A ^ n = (A ^ n) ⊗ₖ (A ^ n)ᴴ := by
  unfold doubleMatrix
  rw [conjTranspose_pow]
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_zero, one_kronecker_one]
  | succ n ih => rw [pow_succ, ih, ← mul_kronecker_mul, ← pow_succ, ← pow_succ]

theorem double_trace (A T U : Matrix D D ℂ) (n : ℕ) :
    ((T ⊗ₖ Uᴴ) * doubleMatrix A ^ n).trace =
      (T * A ^ n).trace * star (U * A ^ n).trace := by
  rw [double_power, ← mul_kronecker_mul, trace_kronecker, ← conjTranspose_mul,
    trace_conjTranspose, trace_mul_comm (A ^ n) U]

theorem double_gram (A T : Matrix D D ℂ) (n : ℕ) :
    (doubleMatrix T * doubleMatrix A ^ n).trace = powerGram T A n :=
  double_trace A T T n

theorem equal_on_overlap {V W : Matrix D D ℂ}
    (hu : ∀ k : ℕ, IsNilpotent (V ^ k - 1))
    (h : Overlap (fun n => (W * V ^ n).trace)) {i k : ℕ}
    (hi : (W * V ^ i).trace ≠ 0) (hk : (W * V ^ (i + k)).trace ≠ 0) :
    (W * V ^ (i + k)).trace = (W * V ^ i).trace := by
  let r := (W * V ^ (i + k)).trace / (W * V ^ i).trace
  have hf (n : ℕ) : (W * V ^ i * (V ^ k) ^ (n + 1)).trace =
      r * (W * V ^ i * (V ^ k) ^ n).trace := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add,
      Nat.mul_succ, ← Nat.add_assoc, show r = (W * V ^ (i + k)).trace / (W * V ^ i).trace from rfl, div_mul_eq_mul_div,
      eq_div_iff hi, mul_comm]
    exact (h i (i + k * n) k hi hk).symm
  have he := geometric_unipotent (hu k) hf hi
  exact (div_eq_one_iff_eq hi).mp he

theorem bounded_readout
    (hu : ∀ k : ℕ, IsNilpotent (doubleMatrix A ^ k - 1))
    (h : Overlap (powerGram T A)) : ∃ C : ℝ, ∀ n : ℕ, ‖(T * A ^ n).trace‖ ≤ C := by
  have he {i j : ℕ} (hij : i ≤ j) (hi : powerGram T A i ≠ 0) (hj : powerGram T A j ≠ 0) :
      ‖(T * A ^ i).trace‖ = ‖(T * A ^ j).trace‖ := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp
    rw [← norm_powerGram, ← norm_powerGram]
    have h' : Overlap (fun n => (doubleMatrix T * doubleMatrix A ^ n).trace) := by
      simpa only [double_gram] using h
    rw [← double_gram] at hi hj ⊢
    rw [← double_gram, equal_on_overlap hu h' hi hj]
  by_cases hn : ∃ n, powerGram T A n ≠ 0
  · obtain ⟨m, hm⟩ := hn
    refine ⟨‖(T * A ^ m).trace‖, fun n => ?_⟩
    by_cases hz : (T * A ^ n).trace = 0
    · rw [hz, norm_zero]
      exact norm_nonneg _
    · have hne := powerGram_ne_zero.mpr hz
      rcases le_total n m with hnm | hmn
      · exact le_of_eq (he hnm hne hm)
      · exact le_of_eq (he hmn hm hne).symm
  · push Not at hn
    refine ⟨0, fun n => ?_⟩
    have hz : (T * A ^ n).trace = 0 := by
      by_contra he
      exact powerGram_ne_zero.mpr he (hn n)
    rw [hz, norm_zero]

variable [Nonempty D]

theorem identity_overlap (ha : A.trace = Fintype.card D) (h : Overlap (powerGram 1 A)) :
    ∀ n : ℕ, (doubleMatrix A ^ n).trace = Fintype.card (D × D) := by
  have h₀ : powerGram 1 A 0 = Fintype.card (D × D) := by
    simp [powerGram]
  have h₁ : powerGram 1 A 1 = powerGram 1 A 0 := by
    simp [powerGram, ha]
  intro n
  have hn := h.constant (h₀.trans_ne (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) h₁ n
  rw [← double_gram, show doubleMatrix (1 : Matrix D D ℂ) = 1 by simp [doubleMatrix],
    Matrix.one_mul] at hn
  exact hn.trans h₀

theorem fixed_readout (ha : A.trace = Fintype.card D) (h : Overlap (powerGram 1 A))
    (ht : Overlap (powerGram T A)) : (T * A).trace = T.trace := by
  have hp := identity_overlap ha h
  have hu := unipotent_power_of_constant_power_trace hp
  obtain ⟨C, hc⟩ := bounded_readout hu ht
  obtain ⟨R, hr⟩ := bounded_readout hu h
  let U := T ⊗ₖ (1 : Matrix D D ℂ)ᴴ
  have hb (n : ℕ) : ‖(U * doubleMatrix A ^ n).trace‖ ≤ C * R := by
    dsimp only [U]
    rw [double_trace, norm_mul, norm_star]
    exact mul_le_mul (hc _) (hr _) (norm_nonneg _) ((norm_nonneg _).trans (hc n))
  have he := bounded_unipotent (unipotent_of_constant_power_trace hp) hb 1
  dsimp only [U] at he
  rw [double_trace, pow_one, Matrix.one_mul, ha, trace_kronecker, trace_conjTranspose,
    trace_one] at he
  exact mul_right_cancel₀ (star_ne_zero.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) he

end
end Holant.Measurement
