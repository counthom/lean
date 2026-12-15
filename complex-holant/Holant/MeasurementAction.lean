import Holant.MeasurementUnitary
import Holant.MeasurementProjective
import Holant.Super

/-!
# Projective order on the exposed superoperators

The matrix and linear-map conventions for Kraus action agree. Both
orientations of the reordered central projection participate in the same
classical tests. They suffice to deduce the singleton and unitary conclusions
without postulating finite order.
-/

namespace Holant.Measurement
open Matrix
open scoped Kronecker
noncomputable section

variable {I D : Type} [Fintype I] [Fintype D] [DecidableEq D]

def asEnd : Super D D →* Module.End ℂ (Sq D) where
  toFun T := ⟨⟨act T, act_add T⟩, act_smul T⟩
  map_one' := LinearMap.ext (fun X => act_one X)
  map_mul' T R := LinearMap.ext (fun X => act_mul T R X)

theorem asEnd_apply (T : Super D D) (X : Sq D) : asEnd T X = act T X := rfl

theorem asEnd_smul (c : ℂ) (T : Super D D) (X : Sq D) :
    asEnd (c • T) X = c • asEnd T X := by
  apply flat_injective
  simp only [asEnd_apply, flat_act, flat_smul, smul_mulVec]

theorem asEnd_kraus (K : I → Sq D) : asEnd (Holant.kraus K) = kraus K :=
  LinearMap.ext (act_kraus K)

theorem hs_nonzero [Nonempty I] {K : I → Sq D} (h : HSOrthonormal K) :
    Holant.kraus K ≠ 0 := by
  intro hz
  have he := act_kraus K (1 : Sq D)
  rw [hz] at he
  have h0 : act (0 : Super D D) 1 = 0 := by
    apply flat_injective
    simp
  simp only [h0, Matrix.mul_one] at he
  obtain ⟨i⟩ := ‹Nonempty I›
  have hh := h.1 i
  rw [gram_sum_zero he.symm i, Matrix.mul_zero, trace_zero] at hh
  exact zero_ne_one hh

/-- The superoperator of conjugation by an invertible matrix. -/
def conjugation : RayMatrix D →* Super D D where
  toFun U := U.val ⊗ₖ (U⁻¹).valᵀ
  map_one' := by simp
  map_mul' U V := by
    rw [Units.val_mul, _root_.mul_inv_rev, Units.val_mul, transpose_mul, mul_kronecker_mul]

theorem conjugation_apply (U : RayMatrix D) (X : Sq D) :
    act (conjugation U) X = U.val * X * (U⁻¹).val := by
  change act (U.val ⊗ₖ (U⁻¹).valᵀ) X = _
  rw [act_kron, transpose_transpose]

theorem conjugation_trace (U : RayMatrix D) :
    (conjugation U).trace = U.val.trace * (U⁻¹).val.trace := by
  change (U.val ⊗ₖ (U⁻¹).valᵀ).trace = _
  rw [trace_kronecker, trace_transpose]

theorem conjugation_unitary (U : RayMatrix D) (hu : (U⁻¹).val = U.valᴴ) :
    conjugation U⁻¹ = (conjugation U)ᴴ := by
  have he : conjugation U = sandwich U.val := by
    change U.val ⊗ₖ (U⁻¹).valᵀ = _
    rw [hu]
    rfl
  rw [he, sandwich_adj, ← hu]
  change (U⁻¹).val ⊗ₖ (U⁻¹⁻¹).valᵀ = sandwich _
  rw [inv_inv, sandwich, hu, conjTranspose_conjTranspose]

variable [Nonempty D]

namespace WordTests
variable {F S : Set (Super D D)} (h : WordTests F S)
include h

theorem projective_end {M : Super D D} {a : ℂ} (ha : a ≠ 0)
    (hm : a • M ∈ Submonoid.closure F) (hn : a • M ≠ 0) : ProjectiveOrder (asEnd M) := by
  obtain ⟨n, hn', c, hc, he⟩ := h.projective_order hm hn
  rw [smul_pow] at he
  refine ⟨n, hn', c / a ^ n, div_ne_zero hc (pow_ne_zero _ ha), fun X => ?_⟩
  apply smul_right_injective (Sq D) (pow_ne_zero n ha)
  dsimp only
  rw [← map_pow, ← asEnd_smul, he, asEnd_smul, map_one, Module.End.one_apply, smul_smul,
    mul_div_cancel₀ _ (pow_ne_zero _ ha)]

theorem hs_exposed [Nonempty I] {K : I → Sq D} (hK : HSOrthonormal K)
    (h₁ : (Fintype.card D : ℂ) • Holant.kraus K ∈ F)
    (h₂ : (Fintype.card D : ℂ) • (Holant.kraus K)ᴴ ∈ F) :
    ∃ U : RayMatrix D, (U⁻¹).val = U.valᴴ ∧
        (∃ i, (∀ j, j = i) ∧ U.val = (Real.sqrt (Fintype.card D) : ℂ) • K i) ∧
        (Fintype.card D : ℂ) • (∑ j, K j ⊗ₖ (K j)ᴴ) = U.val ⊗ₖ (U⁻¹).val ∧
        (Fintype.card D : ℂ) • Holant.kraus K = conjugation U ∧
        (Fintype.card D : ℂ) • (Holant.kraus K)ᴴ = conjugation U⁻¹ := by
  let d := (Fintype.card D : ℂ)
  let L := Holant.kraus K
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hn : d • L ≠ 0 := smul_ne_zero hd (hs_nonzero hK)
  have hn' : d • Lᴴ ≠ 0 := smul_ne_zero hd (by
    intro he
    exact hs_nonzero hK (conjTranspose_conjTranspose L ▸
      congrArg Matrix.conjTranspose he |>.trans conjTranspose_zero))
  have hm := Submonoid.subset_closure h₁
  have hm' := Submonoid.subset_closure h₂
  have hp := h.projective_end hd hm hn
  rw [asEnd_kraus] at hp
  have hh := (Submonoid.closure F).mul_mem hm' hm
  have hu := ((h.invertible hm' hn').mul (h.invertible hm hn)).ne_zero
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul] at hh hu
  have ha := h.projective_end (mul_ne_zero hd hd) hh hu
  rw [kraus_adj, map_mul, asEnd_kraus, asEnd_kraus] at ha
  obtain ⟨U, hU, hi, he, hc⟩ := hs_paired hK hp ha
  have hl : (Fintype.card D : ℂ) • Holant.kraus K = conjugation U := by
    apply super_ext
    intro X
    rw [← asEnd_apply, asEnd_smul, asEnd_kraus, conjugation_apply]
    exact hc X
  refine ⟨U, hU, hi, he, hl, ?_⟩
  rw [conjugation_unitary U hU, ← hl, conjTranspose_smul, star_natCast]

end WordTests
end
end Holant.Measurement
