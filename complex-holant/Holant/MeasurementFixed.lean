import Holant.MeasurementCorner

/-!
# An unchanged corner consists of scalar multiples of unitaries

On a fixed block the products M† M have one common direction. Invertibility
in the corner gives a common direction for M M† as well. Equality of traces
identifies the coefficients and yields a full system of intertwining
equations. A single matrix-unit calculation suffices to finish.
-/

namespace Holant.Measurement
open Matrix
open scoped ComplexOrder
noncomputable section

variable {I D : Type*} [Fintype D] [DecidableEq D]
variable {P A B : Matrix D D ℂ} {M : I → Matrix D D ℂ}

theorem matrix_unit_test (hP : P ≠ 0) (h : ∀ X, A * X * P = P * X * B) :
    ∃ c : ℂ, B = c • P := by
  have hex : ∃ a b, P a b ≠ 0 := by
    by_contra! hz
    exact hP (Matrix.ext hz)
  obtain ⟨a, b, hab⟩ := hex
  refine ⟨A a b / P a b, ?_⟩
  ext i j
  have he := congrArg (fun T => T a j)
    (h (vecMulVec (Pi.single b (1 : ℂ)) (Pi.single i (1 : ℂ))))
  simp only [mul_vecMulVec, vecMulVec_mul, vecMulVec_apply, Matrix.mulVec_single_one,
    Matrix.single_one_vecMul] at he
  rw [Matrix.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hab, mul_comm]
  exact he.symm

namespace Corner
variable (h : Corner P M)
include h

theorem scalar_of_intertwines (hP : P ≠ 0) (hA : A * P = A) (hB : P * B = B)
    (he : ∀ j, A * M j = M j * B) : ∃ c : ℂ, B = c • P := by
  have hall (Y : Matrix D D ℂ) (hy : Y ∈ Submodule.span ℂ (Set.range M)) : A * Y = Y * B := by
    induction hy using Submodule.span_induction with
    | mem _ hm => obtain ⟨j, rfl⟩ := hm; exact he j
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.add_mul, hx, hy]
    | smul a x _ hx => rw [Matrix.mul_smul, Matrix.smul_mul, hx]
  apply matrix_unit_test (A := A) hP
  intro X
  have hx := hall _ (h.full X)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hA, Matrix.mul_assoc (P * X), hB] at hx
  exact hx

variable [Fintype I]

/-- Every label either vanishes or gives back the full block. -/
def Unchanged (P : Matrix D D ℂ) (M : I → Matrix D D ℂ) : Prop :=
  ∀ i, refinement P M i = 0 ∨ refinement P M i = P

theorem normalized_scalar (ht : GramTest M) (he : Unchanged P M) (i : I) :
    ∃ c : ℂ, normalizedProducts P M i = c • P := by
  obtain ⟨c, hc⟩ := (h.cover ht).scalar_multiple i
  change normalizedProducts P M i = c • refinement P M i at hc
  rcases he i with hz | hp
  · exact ⟨0, by rw [hc, hz, smul_zero, zero_smul]⟩
  · exact ⟨c, by rw [hc, hp]⟩

theorem from_normalized (i : I) {c : ℂ} (hn : normalizedProducts P M i = c • P) :
    (M i)ᴴ * M i = c • (gramSum P M * P) := by
  have hu := (isUnit_iff_isUnit_det _).mp h.gram_unit
  rw [← Matrix.mul_smul, ← hn, normalizedProducts, mul_nonsing_inv_cancel_left _ _ hu]

theorem normalized_ne_zero (i : I) (hi : M i ≠ 0) {c : ℂ}
    (hn : normalizedProducts P M i = c • P) : c ≠ 0 := by
  intro he
  have hz := h.from_normalized i hn
  rw [he, zero_smul] at hz
  exact hi (trace_conjTranspose_mul_self_eq_zero_iff.mp (by rw [hz, trace_zero]))

/-- An explicit left inverse in the corner, without assuming the ambient
matrix is invertible. -/
theorem inverse_corner (i : I) (hi : M i ≠ 0) {c : ℂ}
    (hn : normalizedProducts P M i = c • P) :
    ∃ X : Matrix D D ℂ, X * M i = P ∧ M i * X = P := by
  have hc := h.normalized_ne_zero i hi hn
  let X := c⁻¹ • ((gramSum P M)⁻¹ * (M i)ᴴ)
  have hx : X * M i = P := by
    dsimp only [X]
    rw [Matrix.smul_mul, Matrix.mul_assoc]
    exact (congrArg (fun A => c⁻¹ • A) hn).trans (inv_smul_smul₀ hc _)
  have hs : X * P = X := by
    dsimp only [X]
    rw [Matrix.smul_mul, Matrix.mul_assoc, h.adjoint.right]
  have hleft : (1 - P + X) * (1 - P + M i) = 1 := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hx]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, h.idem,
      h.left, hs, sub_self, sub_zero, zero_add, add_zero, sub_add_cancel]
  have hright := congrArg (fun A => A * P) (mul_eq_one_comm.mp hleft)
  change (1 - P + M i) * (1 - P + X) * P = 1 * P at hright
  rw [Matrix.mul_assoc, Matrix.add_mul (1 - P) X, Matrix.sub_mul, Matrix.one_mul, h.idem,
    hs, sub_self, zero_add, Matrix.add_mul] at hright
  have hx' := congrArg (fun A => P * A) hright
  simp only [Matrix.mul_add, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one,
    h.idem, h.left, sub_self, Matrix.zero_mul, zero_add] at hx'
  exact ⟨X, hx, hx'⟩

omit [DecidableEq D] [Fintype I] in
theorem left_proportional (ht : GramTest (fun i => (M i)ᴴ)) (i j : I)
    {X : Matrix D D ℂ} (hx : M i * X = P) :
    ∃ a : ℂ, M j * (M j)ᴴ = a • (M i * (M i)ᴴ) := by
  have he := ht.split i j
  simp only [conjTranspose_conjTranspose] at he
  rcases he with hz | he
  · let Y := M j * (M j)ᴴ
    have hy : P * Y = Y := by rw [show Y = M j * (M j)ᴴ from rfl, ← Matrix.mul_assoc, h.left]
    have hn : (M i)ᴴ * Y = 0 := by
      apply trace_conjTranspose_mul_self_eq_zero_iff.mp
      rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc (M i)]
      have hh : M i * (M i)ᴴ * Y = 0 := hz
      rw [hh, Matrix.mul_zero, trace_zero]
    have hX : Xᴴ * (M i)ᴴ = P := by rw [← conjTranspose_mul, hx, h.hermitian]
    have hzy : Y = 0 := by rw [← hy, ← hX, Matrix.mul_assoc, hn, Matrix.mul_zero]
    exact ⟨0, hzy.trans (zero_smul _ _).symm⟩
  · exact he

theorem common_coefficient (ht : GramTest M) (ha : GramTest (fun i => (M i)ᴴ))
    (he : Unchanged P M) (i j : I) (hi : M i ≠ 0) :
    ∃ c : ℂ, (M j)ᴴ * M j = c • ((M i)ᴴ * M i) ∧ M j * (M j)ᴴ = c • (M i * (M i)ᴴ) := by
  obtain ⟨a, ha'⟩ := h.normalized_scalar ht he i
  obtain ⟨b, hb⟩ := h.normalized_scalar ht he j
  have ha0 := h.normalized_ne_zero i hi ha'
  have hr : (M j)ᴴ * M j = (b / a) • ((M i)ᴴ * M i) := by
    rw [h.from_normalized i ha', h.from_normalized j hb, smul_smul, div_mul_cancel₀ _ ha0]
  obtain ⟨X, _, hx⟩ := h.inverse_corner i hi ha'
  obtain ⟨c, hl⟩ := h.left_proportional ha i j hx
  have hc : c = b / a := by
    have hn : ((M i)ᴴ * M i).trace ≠ 0 := fun h0 => hi (trace_conjTranspose_mul_self_eq_zero_iff.mp h0)
    apply mul_right_cancel₀ hn
    have hr' := congrArg Matrix.trace hr
    have hl' := congrArg Matrix.trace hl
    rw [trace_smul, smul_eq_mul] at hr'
    rw [trace_smul, smul_eq_mul, trace_mul_comm (M i), trace_mul_comm (M j)] at hl'
    exact hl'.symm.trans hr'
  exact ⟨_, hr, by rw [hl, hc]⟩

theorem unchanged_scalar (ht : GramTest M) (ha : GramTest (fun i => (M i)ᴴ))
    (he : Unchanged P M) (i : I) :
    ∃ c : ℂ, (M i)ᴴ * M i = c • P := by
  by_cases hi : M i = 0
  · exact ⟨0, by rw [hi, Matrix.mul_zero, zero_smul]⟩
  have hP : P ≠ 0 := by
    intro hz
    exact hi (by rw [← h.left i, hz, Matrix.zero_mul])
  have hs : M i * (M i)ᴴ * P = M i * (M i)ᴴ := by rw [Matrix.mul_assoc, h.adjoint.right]
  apply h.scalar_of_intertwines hP hs (h.product_left i)
  intro j
  obtain ⟨c, hr, hl⟩ := h.common_coefficient ht ha he i j hi
  by_cases hc : c = 0
  · have hj : M j = 0 := by
      apply trace_conjTranspose_mul_self_eq_zero_iff.mp
      rw [hr, hc, zero_smul, trace_zero]
    rw [hj, Matrix.mul_zero, Matrix.zero_mul]
  · apply smul_right_injective (Matrix D D ℂ) hc
    dsimp only
    rw [← Matrix.smul_mul, ← hl, ← Matrix.mul_smul, ← hr, Matrix.mul_assoc]

end Corner
end
end Holant.Measurement
