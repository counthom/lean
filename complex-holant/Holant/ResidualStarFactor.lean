import Holant.ResidualSite
import Holant.MeasurementBlocks
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range

/-!
# Unitary coordinates for an adjoint-closed matrix factor

The initial algebra homomorphism can be a similarity. Averaging the
matrix-unit rows gives a positive metric in its range. Its square root
straightens the homomorphism without changing that range.
-/

namespace Holant.Residual.Factor
open Matrix Measurement Classical Function
open scoped MatrixOrder ComplexOrder
noncomputable section

variable {E D : Type} [Fintype E] [Fintype D] [DecidableEq E] [DecidableEq D]
  (T : Sq E →ₐ[ℂ] Sq D) (o : E)

def metric := ∑ i, (T (single o i 1))ᴴ * T (single o i 1)

theorem row_resolution : ∑ i, T (single i o 1) * T (single o i 1) = 1 := by
  simp only [← map_mul, single_mul_single_same, mul_one, ← map_sum, sum_single_one, map_one]

theorem metric_positive : (metric T o).PosDef := by
  have hp : (metric T o).PosSemidef := posSemidef_sum _ fun i _ =>
    posSemidef_conjTranspose_mul_self _
  apply hp.posDef_iff_isUnit.mpr
  have hi : Injective (LinearMap.mulLeft ℂ (metric T o)) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro X hx
    change metric T o * X = 0 at hx
    have hz : (∑ i, ((T (single o i 1) * X)ᴴ * (T (single o i 1) * X)).trace) = 0 := by
      have hh := congrArg (fun M => (Xᴴ * M).trace) hx
      simp only [metric, Matrix.sum_mul, Matrix.mul_sum, trace_sum, Matrix.mul_zero,
        trace_zero, Matrix.mul_assoc] at hh
      simpa only [conjTranspose_mul, Matrix.mul_assoc] using hh
    have he := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => (posSemidef_conjTranspose_mul_self (T (single o i 1) * X)).trace_nonneg)).mp hz
    rw [← Matrix.one_mul X, ← row_resolution T o, Matrix.sum_mul]
    exact Finset.sum_eq_zero fun i h => by
      rw [Matrix.mul_assoc, trace_conjTranspose_mul_self_eq_zero_iff.mp (he i h), Matrix.mul_zero]
  obtain ⟨Y, hy⟩ := LinearMap.injective_iff_surjective.mp hi 1
  exact (isUnit_iff_isUnit_det _).mpr (isUnit_det_of_right_inverse (B := Y) hy)

theorem metric_single (a b : E) (z : ℂ) :
    metric T o * T (single a b z) = (T (single a b z)ᴴ)ᴴ * metric T o := by
  rw [metric, Matrix.sum_mul, Matrix.mul_sum, Finset.sum_eq_single a]
  · symm
    rw [Finset.sum_eq_single b]
    · rw [conjTranspose_single, ← Matrix.mul_assoc, ← conjTranspose_mul, ← map_mul,
        single_mul_single_same, one_mul, Matrix.mul_assoc, ← map_mul,
        single_mul_single_same, one_mul]
      have hs (i : E) (c : ℂ) : single o i c = c • single o i (1 : ℂ) :=
        by rw [Matrix.smul_single, smul_eq_mul, mul_one]
      rw [hs a (star z), hs b z, map_smul, map_smul, conjTranspose_smul, star_star,
        Matrix.smul_mul, Matrix.mul_smul]
    · intro i _ h
      rw [conjTranspose_single, ← Matrix.mul_assoc, ← conjTranspose_mul, ← map_mul,
        single_mul_single_of_ne _ _ _ _ h, map_zero, conjTranspose_zero, Matrix.zero_mul]
    · simp
  · intro i _ h
    rw [Matrix.mul_assoc, ← map_mul, single_mul_single_of_ne _ _ _ _ h, map_zero, Matrix.mul_zero]
  · simp

theorem metric_move (X : Sq E) :
    metric T o * T X = (T Xᴴ)ᴴ * metric T o := by
  conv_lhs => arg 2; rw [matrix_eq_sum_single X]
  conv_rhs => arg 1; rw [matrix_eq_sum_single X]
  simp only [map_sum, conjTranspose_sum, Matrix.mul_sum, Matrix.sum_mul, metric_single]

def Closed : Prop := ∀ X, (T X)ᴴ ∈ T.range

namespace Closed
variable {T} (h : Closed T)
include h

theorem metric_mem : metric T o ∈ T.range :=
  T.range.sum_mem fun _ _ => T.range.mul_mem (h _) ⟨_, rfl⟩

theorem sqrt_mem : CFC.sqrt (metric T o) ∈ T.range := by
  let S : StarSubalgebra ℂ (Sq D) :=
    ⟨T.range, by rintro _ ⟨X, rfl⟩; exact h X⟩
  let hc : IsClosed (S : Set (Sq D)) := T.range.toSubmodule.closed_of_finiteDimensional
  have hm : metric T o ∈ S := h.metric_mem o
  rw [CFC.sqrt_eq_real_sqrt _ (metric_positive T o).posSemidef.nonneg]
  exact cfcₙ_mem (s := S) (𝕜' := ℂ) Real.sqrt hm

end Closed

theorem inv_mem {S : Sq D} (h : S ∈ T.range) (hu : IsUnit S) : S⁻¹ ∈ T.range := by
  have hi : Injective (LinearMap.mulLeft ℂ (⟨S, h⟩ : T.range)) := by
    intro X Y he
    exact Subtype.ext (hu.mul_right_inj.mp (congrArg Subtype.val he))
  obtain ⟨Y, he⟩ := LinearMap.injective_iff_surjective.mp hi 1
  have he' : S * Y.val = 1 := congrArg Subtype.val he
  rw [Matrix.inv_eq_right_inv he']
  exact Y.property


theorem metric_root_unit : IsUnit (CFC.sqrt (metric T o)) :=
  (CFC.isUnit_sqrt_iff _ (metric_positive T o).posSemidef.nonneg).mpr
    (metric_positive T o).isUnit

def similar (S : Sq D) (hs : IsUnit S) : Sq E →ₐ[ℂ] Sq D := by
  let R := TraceEmbedding.coordinates S S⁻¹
    (nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hs))
  refine AlgHom.ofLinearMap (R.repr.comp T.toLinearMap) ?_ ?_
  · change S * T 1 * S⁻¹ = 1
    rw [map_one, Matrix.mul_one, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hs)]
  · intro X Y
    change R.repr (T (X * Y)) = R.repr (T X) * R.repr (T Y)
    rw [map_mul, R.mul]

theorem similar_range {S : Sq D} (h : S ∈ T.range) (hs : IsUnit S) :
    (similar T S hs).range = T.range := by
  have hi := inv_mem T h hs
  ext Z
  constructor
  · rintro ⟨X, rfl⟩
    exact T.range.mul_mem (T.range.mul_mem h ⟨X, rfl⟩) hi
  · intro hz
    obtain ⟨X, he⟩ := T.range.mul_mem (T.range.mul_mem hi hz) h
    refine ⟨X, ?_⟩
    change S * T X * S⁻¹ = Z
    change T X = S⁻¹ * Z * S at he
    have hu := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hs)
    rw [he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, Matrix.one_mul,
      Matrix.mul_assoc, hu, Matrix.mul_one]

theorem similar_adjoint (X : Sq E) :
    (similar T _ (metric_root_unit T o) X)ᴴ = similar T _ (metric_root_unit T o) Xᴴ := by
  let R := CFC.sqrt (metric T o)
  have hu : IsUnit R := metric_root_unit T o
  have hh : Rᴴ = R := (CFC.sqrt_nonneg _).posSemidef.isHermitian.eq
  have hs : R * R = metric T o := by rw [← sq]; exact CFC.sq_sqrt _ (metric_positive T o).posSemidef.nonneg
  have hi := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu)
  have hj := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hu)
  change (R * T X * R⁻¹)ᴴ = R * T Xᴴ * R⁻¹
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_nonsing_inv, hh]
  apply hu.mul_right_inj.mp
  apply hu.mul_left_inj.mp
  rw [← Matrix.mul_assoc R R⁻¹, hi, Matrix.one_mul, Matrix.mul_assoc (T X)ᴴ, hs,
    ← Matrix.mul_assoc R (R * _), Matrix.mul_assoc (R * _), hj, Matrix.mul_one,
    ← Matrix.mul_assoc, hs, metric_move, conjTranspose_conjTranspose]

theorem trace_formula (X : Sq E) : (T X).trace = (T (single o o 1)).trace * X.trace := by
  calc
    _ = ∑ i, (T (single o i 1) * T X * T (single i o 1)).trace := by
      conv_lhs => rw [← Matrix.one_mul (T X), ← row_resolution T o, Matrix.sum_mul, trace_sum]
      exact Finset.sum_congr rfl fun _ _ => (trace_mul_cycle _ _ _).symm
    _ = _ := by
      change _ = (T (single o o 1)).trace * ∑ i, X i i
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have he : single o o (X i i) = (X i i) • single o o (1 : ℂ) := by
        rw [Matrix.smul_single, smul_eq_mul, mul_one]
      rw [← map_mul, ← map_mul, single_mul_mul_single, one_mul, mul_one, he,
        map_smul, trace_smul, smul_eq_mul, mul_comm]

include o in
theorem trace_model [Nonempty D] (h : ∀ X, (T X)ᴴ = T Xᴴ) :
    ∃ U : TraceEmbedding E D, U.repr = T.toLinearMap := by
  have hp : Projection (T (single o o 1)) := by
    constructor
    · rw [h, conjTranspose_single, star_one]
    · rw [← map_mul, single_mul_single_same, mul_one]
  let r := (T (single o o 1)).rank
  have hr : r ≠ 0 := by
    intro he
    have he' := trace_formula T o 1
    rw [map_one, hp.trace_rank, show (T (single o o 1)).rank = 0 from he,
      Nat.cast_zero, zero_mul, trace_one] at he'
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero he'
  exact ⟨⟨T.toLinearMap, map_mul T, r, Nat.pos_of_ne_zero hr,
    fun X => (trace_formula T o X).trans (congrArg (· * X.trace) hp.trace_rank)⟩, rfl⟩

theorem Closed.realize [Nonempty E] [Nonempty D] {T : Sq E →ₐ[ℂ] Sq D} (h : Closed T) :
    ∃ U : TraceEmbedding E D, Realizes U (· ∈ T.range) := by
  let i := Classical.arbitrary E
  let R := similar T _ (metric_root_unit T i)
  have hr : R.range = T.range := similar_range T (h.sqrt_mem i) _
  obtain ⟨U, hu⟩ := trace_model R i (similar_adjoint T i)
  refine ⟨U, ?_, ?_, ?_⟩
  · rw [hu]
    exact map_one R
  · intro X
    rw [hu]
    exact similar_adjoint T i X
  · intro X
    rw [hu, ← hr]
    exact Iff.rfl

end
end Holant.Residual.Factor
