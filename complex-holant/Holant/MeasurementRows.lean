import Holant.MeasurementDual

/-!
# Integral lifts for the uniform measurement

A change in one coordinate in the second half of a row makes its sum exactly
zero. The identity minor is preserved over the integers. With modulus 2N the
quadratic exponent in the projective product is divisible by N.
-/

namespace Holant.Measurement
open Matrix

variable {D : Type*} [Fintype D] [DecidableEq D] {q : ℕ}

/-- The properties of the lifted rows used in the representation argument. -/
structure IntegerRows (q : ℕ) (v : D → D ⊕ D → ℤ) : Prop where
  left : ∀ i j, v i (Sum.inl j) = if i = j then 1 else 0
  total : ∀ i, ∑ j, v i j = 0
  orthogonal : ∀ i j, (q : ℤ) ∣ v i ⬝ᵥ v j

theorem lift_row [NeZero q] {A : Matrix D D (ZMod q)}
    (hs : A *ᵥ (fun _ => 1) = (fun _ => -1)) (i : D) :
    ∃ v : D ⊕ D → ℤ, (∀ j, (v j : ZMod q) = codeRow A i j) ∧
      (∀ j, v (Sum.inl j) = if i = j then 1 else 0) ∧ ∑ j, v j = 0 := by
  let w : D ⊕ D → ℤ := Sum.elim (Pi.single i 1) (fun j => (A i j).val)
  have hc (j) : (w j : ZMod q) = codeRow A i j := by
    cases j with
    | inl l => by_cases hl : l = i <;> simp [w, codeRow, hl]
    | inr l => simp [w, codeRow]
  let s := ∑ j, w j
  have hz : (s : ZMod q) = 0 := by
    simp only [s, Int.cast_sum, hc]
    exact rowSpan_sum_zero hs _ (Submodule.subset_span (Set.mem_range_self i))
  refine ⟨fun j => w j - (if Sum.inr i = j then s else 0), ?_, ?_, ?_⟩
  · intro j
    simp only [Int.cast_sub, apply_ite, hz, ite_self, sub_zero, hc]
  · intro j
    simp [w, Pi.single_apply, eq_comm]
  · rw [Finset.sum_sub_distrib, Fintype.sum_ite_eq]
    exact sub_self _

theorem lift_matrix [NeZero q] {A : Matrix D D (ZMod q)}
    (ha : A * Aᵀ = -1) (hs : A *ᵥ (fun _ => 1) = (fun _ => -1)) :
    ∃ v : D → D ⊕ D → ℤ, IntegerRows q v ∧
      ∀ i j, (v i j : ZMod q) = codeRow A i j := by
  choose v hv hl ht using fun i => lift_row hs i
  refine ⟨v, ⟨hl, ht, ?_⟩, hv⟩
  intro i j
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  have he := encode_orthogonal ha (Pi.single i 1) (Pi.single j 1)
  rw [encode_single, encode_single] at he
  simp only [dotProduct, Int.cast_sum, Int.cast_mul, hv]
  exact he

theorem exists_integer_rows (hq : 0 < q) :
    ∃ v : Index q → Index q ⊕ Index q → ℤ, IntegerRows q v := by
  have : NeZero q := ⟨hq.ne'⟩
  obtain ⟨A, ha, hs⟩ := exists_code_matrix hq
  obtain ⟨v, hv, _⟩ := lift_matrix ha hs
  exact ⟨v, hv⟩

/-- The projective exponent for an arbitrary integral power. -/
def pairs (k : ℤ) := k * (k - 1) / 2

theorem two_pairs (k : ℤ) : 2 * pairs k = k * (k - 1) := by
  obtain ⟨l, hl⟩ := Int.even_mul_pred_self k
  unfold pairs
  omega

theorem pairs_succ (k : ℤ) : pairs (k + 1) = pairs k + k := by
  linarith [two_pairs k, two_pairs (k + 1)]

omit [DecidableEq D] in
theorem pairs_divisible {N : ℕ} {u : D → ℤ} (hs : ∑ i, u i = 0)
    (hn : ((2 * N : ℕ) : ℤ) ∣ u ⬝ᵥ u) : (N : ℤ) ∣ ∑ i, pairs (u i) := by
  obtain ⟨t, ht⟩ := hn
  have he : 2 * (∑ i, pairs (u i)) = u ⬝ᵥ u := by
    simp only [Finset.mul_sum, two_pairs, mul_sub, mul_one, Finset.sum_sub_distrib,
      hs, sub_zero, dotProduct]
  refine ⟨t, ?_⟩
  push_cast at ht
  linarith

theorem IntegerRows.pairs_divisible {N : ℕ} {v : D → D ⊕ D → ℤ}
    (h : IntegerRows (2 * N) v) (i : D) : (N : ℤ) ∣ ∑ j, pairs (v i j) :=
  Measurement.pairs_divisible (h.total i) (h.orthogonal i i)

theorem IntegerRows.dot_divisible {N : ℕ} {v : D → D ⊕ D → ℤ}
    (h : IntegerRows (2 * N) v) (i j : D) : (N : ℤ) ∣ v i ⬝ᵥ v j := by
  apply dvd_trans _ (h.orthogonal i j)
  rw [Nat.cast_mul]
  exact dvd_mul_left _ _

end Holant.Measurement
