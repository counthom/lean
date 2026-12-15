import Holant.MeasurementCode

/-!
# The free self-dual code

All statements about the row span are over a commutative ring, including rings
with zero divisors. The first coordinates give a linear equivalence with the
free module indexed by the rows.
-/

namespace Holant.Measurement
open Matrix

variable {D R : Type*} [Fintype D] [CommRing R]

/-- Multiplication of a row vector by the generator [I | A]. -/
def encode (A : Matrix D D R) : (D → R) →ₗ[R] (D ⊕ D → R) where
  toFun x := Sum.elim x (x ᵥ* A)
  map_add' x y := by
    funext j
    cases j <;> simp [Matrix.add_vecMul]
  map_smul' c x := by
    funext j
    cases j <;> simp [Matrix.smul_vecMul]

theorem encode_injective (A : Matrix D D R) : Function.Injective (encode A) :=
  fun _ _ h => funext fun i => congrFun h (Sum.inl i)

theorem encode_dot (A : Matrix D D R) (u x y : D → R) :
    encode A u ⬝ᵥ Sum.elim x y = u ⬝ᵥ (x + A *ᵥ y) := by
  change Sum.elim u (u ᵥ* A) ⬝ᵥ _ = _
  rw [sumElim_dotProduct_sumElim, dotProduct_add, dotProduct_mulVec]

variable [DecidableEq D]

/-- The i-th row of [I | A]. -/
def codeRow (A : Matrix D D R) (i : D) : D ⊕ D → R := Sum.elim (Pi.single i 1) (A i)

def rowSpan (A : Matrix D D R) := Submodule.span R (Set.range (codeRow A))

theorem encode_single (A : Matrix D D R) (i : D) :
    encode A (Pi.single i 1) = codeRow A i := by
  change Sum.elim _ (Pi.single i 1 ᵥ* A) = _
  rw [single_one_vecMul]
  rfl

theorem rowSpan_eq_range (A : Matrix D D R) : rowSpan A = (encode A).range := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨_, encode_single A i⟩
  · rintro _ ⟨x, rfl⟩
    have he : x = ∑ i, x i • (Pi.single i (1 : R)) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [he, map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul, encode_single]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

theorem rowSpan_free (A : Matrix D D R) : Module.Free R (rowSpan A) := by
  rw [rowSpan_eq_range]
  exact Module.Free.of_equiv (LinearEquiv.ofInjective _ (encode_injective A))

variable {A : Matrix D D R}

theorem transpose_gram (ha : A * Aᵀ = -1) : Aᵀ * A = -1 := by
  have he : A * -Aᵀ = 1 := by rw [Matrix.mul_neg, ha, neg_neg]
  have hh := mul_eq_one_comm.mp he
  rwa [Matrix.neg_mul, neg_eq_iff_eq_neg] at hh

theorem encode_orthogonal (ha : A * Aᵀ = -1) (u v : D → R) :
    encode A u ⬝ᵥ encode A v = 0 := by
  change encode A u ⬝ᵥ Sum.elim v (v ᵥ* A) = 0
  rw [encode_dot, ← mulVec_transpose, mulVec_mulVec, ha, neg_mulVec, one_mulVec,
    add_neg_cancel, dotProduct_zero]

theorem rowSpan_self_dual (ha : A * Aᵀ = -1) (z : D ⊕ D → R) :
    z ∈ rowSpan A ↔ ∀ u ∈ rowSpan A, u ⬝ᵥ z = 0 := by
  rw [rowSpan_eq_range]
  constructor
  · rintro ⟨v, rfl⟩ _ ⟨u, rfl⟩
    exact encode_orthogonal ha u v
  · intro h
    let x := fun i => z (Sum.inl i)
    let y := fun i => z (Sum.inr i)
    have hz : z = Sum.elim x y := by funext i; cases i <;> rfl
    have he : x + A *ᵥ y = 0 := by
      funext i
      have hh := h _ ⟨Pi.single i 1, rfl⟩
      rw [hz, encode_dot, single_dotProduct, one_mul] at hh
      exact hh
    have hy : x ᵥ* A = y := by
      rw [← mulVec_transpose, eq_neg_of_add_eq_zero_left he, mulVec_neg, mulVec_mulVec,
        transpose_gram ha, neg_mulVec, one_mulVec, neg_neg]
    refine ⟨x, ?_⟩
    change Sum.elim x (x ᵥ* A) = z
    rw [hy, ← hz]

theorem rowSpan_sum_zero (hs : A *ᵥ (fun _ => 1) = (fun _ => -1))
    (z : D ⊕ D → R) (hz : z ∈ rowSpan A) : ∑ j, z j = 0 := by
  rw [rowSpan_eq_range] at hz
  obtain ⟨x, rfl⟩ := hz
  have he := encode_dot A x (fun _ => 1) (fun _ => 1)
  have hzero : (fun _ : D => (1 : R)) + A *ᵥ (fun _ => 1) = 0 := by
    rw [hs]
    funext i
    exact add_neg_cancel _
  rw [hzero, dotProduct_zero] at he
  have h1 : Sum.elim (fun _ : D => (1 : R)) (fun _ : D => 1) = fun _ => 1 := by
    funext j
    cases j <;> rfl
  rw [h1] at he
  simpa only [dotProduct, mul_one] using he

/-- Lemma 12.5, including freeness, self-duality and the sum constraint. -/
theorem self_dual_code {q : ℕ} (hq : 2 ≤ q) :
    ∃ B : Matrix (Index q) (Index q) (ZMod q),
      B * Bᵀ = -1 ∧ B *ᵥ (fun _ => 1) = (fun _ => -1) ∧
      Module.Free (ZMod q) (rowSpan B) ∧
      (∀ z, z ∈ rowSpan B ↔ ∀ u ∈ rowSpan B, u ⬝ᵥ z = 0) ∧
      (∀ z ∈ rowSpan B, ∑ i, z i = 0) := by
  obtain ⟨B, hb, hs⟩ := exists_code_matrix (show 0 < q by omega)
  exact ⟨B, hb, hs, rowSpan_free B, rowSpan_self_dual hb, rowSpan_sum_zero hs⟩

end Holant.Measurement
