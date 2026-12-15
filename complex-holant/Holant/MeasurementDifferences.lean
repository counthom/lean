import Holant.ResidualCharpoly

/-!
# Power traces and finite differences for the projective group argument

Constant traces of all powers imply unipotence. A bounded scalar readout of
powers of a unipotent matrix is constant. The same holds for a geometric
readout. The proof uses differences directly and does not enumerate roots
of a characteristic polynomial.
-/

namespace Holant.Measurement
open Matrix
open scoped Algebra
noncomputable section

variable {D : Type*} [Fintype D] [DecidableEq D]
variable {A X T : Matrix D D ℂ}

theorem nilpotent_of_power_pairing (hx : X ∈ ℂ[A]) (h : ∀ n : ℕ, (X * A ^ n).trace = 0) :
    IsNilpotent X := by
  apply Holant.Residual.nilpotent_of_trace_radical
  intro Y hy
  have he : Y ∈ ℂ[A] := (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hx)) hy
  rw [Algebra.adjoin_singleton_eq_range_aeval] at he
  obtain ⟨p, rfl⟩ := he
  clear hy
  change (X * Polynomial.aeval A p).trace = 0
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Matrix.mul_add, trace_add, hp, hq, zero_add]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul, trace_smul, h, smul_zero]

theorem exists_nonzero_power_trace (hn : ¬ IsNilpotent A) :
    ∃ n : ℕ, 0 < n ∧ (A ^ n).trace ≠ 0 := by
  by_contra! hz
  apply hn
  apply nilpotent_of_power_pairing (Algebra.self_mem_adjoin_singleton ℂ A)
  intro n
  rw [← pow_succ']
  exact hz _ (Nat.succ_pos _)

theorem unipotent_of_constant_power_trace (h : ∀ n : ℕ, (A ^ n).trace = Fintype.card D) :
    IsNilpotent (A - 1) := by
  apply nilpotent_of_power_pairing ((ℂ[A]).sub_mem
    (Algebra.self_mem_adjoin_singleton ℂ A) (ℂ[A]).one_mem)
  intro n
  rw [Matrix.sub_mul, Matrix.one_mul, ← pow_succ', trace_sub, h, h, sub_self]

/-- Every arithmetic subsequence has finite differences of finite order too. -/
theorem unipotent_power_of_constant_power_trace
    (h : ∀ n : ℕ, (A ^ n).trace = Fintype.card D) (k : ℕ) :
    IsNilpotent (A ^ k - 1) := by
  apply unipotent_of_constant_power_trace
  intro n
  rw [← pow_mul, h]

theorem geometric_unipotent {r : ℂ} (ha : IsNilpotent (A - 1))
    (hf : ∀ n : ℕ, (T * A ^ (n + 1)).trace = r * (T * A ^ n).trace)
    (ht : T.trace ≠ 0) : r = 1 := by
  have hd (m n : ℕ) :
      (T * (A - 1) ^ m * A ^ n).trace = (r - 1) ^ m * (T * A ^ n).trace := by
    induction m generalizing n with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, one_mul]
    | succ m ih =>
      rw [pow_succ, ← Matrix.mul_assoc T, Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul,
        ← pow_succ', Matrix.mul_sub, trace_sub, ih, ih, hf, pow_succ]
      ring
  obtain ⟨m, hm⟩ := ha
  have he := hd m 0
  rw [hm, Matrix.mul_zero, Matrix.zero_mul, trace_zero, pow_zero, Matrix.mul_one] at he
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero
    ((mul_eq_zero.mp he.symm).resolve_right ht))

private theorem bounded_affine {f : ℕ → ℂ} {c : ℂ} {C : ℝ} (hb : ∀ n, ‖f n‖ ≤ C)
    (hf : ∀ n, f (n + 1) - f n = c) : c = 0 := by
  have he (n : ℕ) : f n - f 0 = (n : ℂ) * c := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← ih, ← hf n]
      ring
  by_contra hc
  have hn := norm_pos_iff.mpr hc
  obtain ⟨n, hgt⟩ := exists_nat_gt ((C + C) / ‖c‖)
  have he' : (n : ℝ) * ‖c‖ ≤ C + C := by
    rw [← norm_natCast (α := ℂ), ← norm_mul, ← he]
    exact (norm_sub_le _ _).trans (add_le_add (hb _) (hb _))
  exact (not_lt_of_ge he') ((div_lt_iff₀ hn).mp hgt)

private theorem bounded_differences {m : ℕ} (hm : T * (A - 1) ^ m = 0)
    {C : ℝ} (hb : ∀ n : ℕ, ‖(T * A ^ n).trace‖ ≤ C) :
    ∀ n : ℕ, (T * A ^ n).trace = T.trace := by
  induction m generalizing T C with
  | zero =>
    rw [pow_zero, Matrix.mul_one] at hm
    intro n
    rw [hm, Matrix.zero_mul]
  | succ m ih =>
    let U := T * (A - 1)
    have hu : U * (A - 1) ^ m = 0 := by
      rw [pow_succ', ← Matrix.mul_assoc] at hm
      exact hm
    have hd (n : ℕ) : (U * A ^ n).trace =
        (T * A ^ (n + 1)).trace - (T * A ^ n).trace := by
      rw [show U = T * (A - 1) from rfl, Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul,
        ← pow_succ', Matrix.mul_sub, trace_sub]
    have hb' (n : ℕ) : ‖(U * A ^ n).trace‖ ≤ C + C := by
      rw [hd]
      exact (norm_sub_le _ _).trans (add_le_add (hb _) (hb _))
    have hc : U.trace = 0 := bounded_affine hb (fun n => (hd n).symm.trans (ih hu hb' n))
    intro n
    induction n with
    | zero => rw [pow_zero, Matrix.mul_one]
    | succ n hin =>
      have he := (hd n).symm.trans ((ih hu hb' n).trans hc)
      exact (sub_eq_zero.mp he).trans hin

theorem bounded_unipotent {C : ℝ} (ha : IsNilpotent (A - 1))
    (hb : ∀ n : ℕ, ‖(T * A ^ n).trace‖ ≤ C) (n : ℕ) :
    (T * A ^ n).trace = T.trace := by
  obtain ⟨m, hm⟩ := ha
  exact bounded_differences (m := m) (by rw [hm, Matrix.mul_zero]) hb n

end
end Holant.Measurement
