import Holant.Residual
import Holant.MeasurementBendTrace

/-!
# Comparing joint marginals without comparing the spectator frames

The first doubled slot is tested on two words together, while the
second doubled slot is tested only on the two diagonal words.
The unnormalized Gram matrices suffice on both sides.
-/

namespace Holant.Residual
open Matrix Measurement
open scoped ComplexOrder
noncomputable section

variable {A B I J : Type}

/-- Move the two occurrences of the first slot to the row index. -/
def doubled (H : Sq (A × B)) : Matrix (A × A) (B × B) ℂ :=
  of fun i j => H (i.1, j.1) (i.2, j.2)

theorem doubled_injective : Function.Injective (doubled (A := A) (B := B)) := by
  intro H K he
  ext ⟨i, j⟩ ⟨k, l⟩
  exact congrArg (fun M => M (i, k) (j, l)) he

def opposite (H : Sq (A × B)) : Sq (B × A) := H.submatrix Prod.swap Prod.swap

theorem doubled_opposite (H : Sq (A × B)) : doubled (opposite H) = (doubled H)ᵀ := rfl

variable [Fintype B]

def jointCross (H K : Sq (A × B)) : Sq (A × A) :=
  realigned (doubled H * (doubled K)ᴴ)

theorem jointCross_apply (H K : Sq (A × B)) (hk : K.IsHermitian) (i j k l) :
    jointCross H K (i, j) (k, l) = ∑ s, ∑ t, H (i, s) (k, t) * K (j, t) (l, s) := by
  rw [jointCross, realigned_entry, mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  exact congrArg (H (i, s) (k, t) * ·) (congrArg (fun M => M (j, t) (l, s)) hk.eq)

variable [Fintype A]

theorem gram_compare {X Y : Matrix A B ℂ} {c d : ℂ}
    (hl : X * Yᴴ = c • (X * Xᴴ)) (hr : Yᴴ * Y = d • (Xᴴ * X)) : Y = star c • X := by
  let N := Yᴴ - c • Xᴴ
  have hx : X * N = 0 := by rw [show N = _ from rfl, Matrix.mul_sub, hl, Matrix.mul_smul, sub_self]
  have hy : Y * N = 0 := by
    apply trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Yᴴ, hr, Matrix.smul_mul,
      Matrix.mul_assoc Xᴴ, hx, Matrix.mul_zero, smul_zero, Matrix.mul_zero, trace_zero]
  have hz : N = 0 := by
    apply trace_conjTranspose_mul_self_eq_zero_iff.mp
    have hh : Nᴴ = Y - star c • X := by
      rw [show N = _ from rfl, conjTranspose_sub, conjTranspose_smul,
        conjTranspose_conjTranspose, conjTranspose_conjTranspose]
    rw [hh, Matrix.sub_mul, hy, Matrix.smul_mul, hx, smul_zero, sub_zero, trace_zero]
  have he := congrArg Matrix.conjTranspose (sub_eq_zero.mp hz)
  simpa only [conjTranspose_smul, conjTranspose_conjTranspose] using he

theorem jointCross_compare {H K : Sq (A × B)} {c d : ℂ}
    (hl : jointCross H K = c • jointCross H H)
    (hr : jointCross (opposite K) (opposite K) = d • jointCross (opposite H) (opposite H)) :
    K = star c • H := by
  have hx := realigned_injective
    (show realigned (doubled H * (doubled K)ᴴ) =
      realigned (c • (doubled H * (doubled H)ᴴ)) from hl)
  have hy := realigned_injective
    (show realigned (doubled (opposite K) * (doubled (opposite K))ᴴ) =
      realigned (d • (doubled (opposite H) * (doubled (opposite H))ᴴ)) from hr)
  have ht := congrArg Matrix.transpose hy
  simp only [doubled_opposite, transpose_mul, transpose_smul, transpose_transpose,
    conjTranspose_transpose, transpose_map] at ht
  apply doubled_injective
  exact gram_compare hx (d := d) ht

omit [Fintype B] in
theorem jointRanges_of_unit [DecidableEq A] {F : I → Sq A} {X : Sq A}
    (hx : X ∈ Set.range F) (hu : IsUnit X) : JointRanges F := by
  obtain ⟨i, rfl⟩ := hx
  apply eq_top_iff.mpr
  intro u _
  refine Submodule.mem_iSup_of_mem i ⟨(F i)⁻¹ *ᵥ u, ?_⟩
  rw [mulVecLin_apply, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu),
    one_mulVec]

variable [DecidableEq A] [Nonempty A] [Fintype I]

omit [Fintype B] in
theorem ReversedTrace.compare {F : I → Sq A} (h : ReversedTrace F) {X Y : Sq A}
    (hx : X ∈ Set.range F) (hy : Y ∈ Set.range F) (hu : IsUnit X) :
    ∃ c : ℂ, Y = c • X := by
  have hr := jointRanges_of_unit hx hu
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  exact (h.proportional hr hu.ne_zero).2 j

theorem marginal_of_joint_tests [DecidableEq B] [Nonempty B] [Fintype J]
    {F : I → Sq (A × A)} {G : J → Sq (B × B)} {H K : Sq (A × B)}
    (hf : ReversedTrace F) (hg : ReversedTrace G)
    (hl : IsUnit (jointCross H H)) (hr : IsUnit (jointCross (opposite H) (opposite H)))
    (hx : jointCross H H ∈ Set.range F) (hy : jointCross H K ∈ Set.range F)
    (hx' : jointCross (opposite H) (opposite H) ∈ Set.range G)
    (hy' : jointCross (opposite K) (opposite K) ∈ Set.range G) :
    ∃ c : ℂ, K = c • H := by
  obtain ⟨c, hc⟩ := hf.compare hx hy hl
  obtain ⟨d, hd⟩ := hg.compare hx' hy' hr
  exact ⟨star c, jointCross_compare hc hd⟩

end
end Holant.Residual
