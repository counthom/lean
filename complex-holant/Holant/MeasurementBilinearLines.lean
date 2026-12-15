import Holant.MeasurementRankTest

/-!
# Bilinear matrix-space lines

A rank-one idempotent on matrix space is a single tensor after
realignment. The scalar partial trace identifies the two entries as
inverses after the dimension correction. Centrality of the original
lines then forces projective commutation.
-/

namespace Holant.Measurement
open Matrix
open scoped Kronecker
noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] {P Q : Super T T}

theorem line_tensor (hp : P * P = P) (hr : P.rank = 1) :
    ∃ X Y : Sq T, realigned P = X ⊗ₖ Y := by
  have hh := split_idempotent (show IsIdempotentElem P from hp)
  rw [hr] at hh
  obtain ⟨E, R, he, _⟩ := hh
  refine ⟨of fun i k => E (i, k) 0, of fun j l => R 0 (l, j), ?_⟩
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [realigned_entry, ← he, mul_apply, Fin.sum_univ_one]
  rfl

def LineRep (P : Super T T) (U : RayMatrix T) : Prop :=
  (Fintype.card T : ℂ) • realigned P = gateOf U

theorem line_of_rank_one (hp : P * P = P) (hr : P.rank = 1)
    (hl : ∃ c : ℂ, act (shuffle P) 1 = c • 1) :
    ∃ U, LineRep P U := by
  obtain ⟨X, Y, he⟩ := line_tensor hp hr
  obtain ⟨c, hc⟩ := hl
  have ht := trace_bend_one P
  rw [hc, trace_smul, smul_eq_mul, Matrix.trace_one,
    trace_rank_idem (show IsIdempotentElem P from hp), hr, Nat.cast_one] at ht
  rw [← bend_realigned, he, bend_kron, act_kron, transpose_transpose, Matrix.mul_one] at hc
  have hi : X * ((Fintype.card T : ℂ) • Y) = 1 := by
    rw [Matrix.mul_smul, hc, smul_smul, mul_comm, ht, one_smul]
  let U : RayMatrix T := ⟨X, (Fintype.card T : ℂ) • Y, hi, mul_eq_one_comm.mp hi⟩
  refine ⟨U, ?_⟩
  rw [LineRep, he, ← kronecker_smul]
  rfl

namespace LineRep
variable {U V : RayMatrix T} (hu : LineRep P U)
include hu

theorem conjugates :
    (Fintype.card T : ℂ) • shuffle P = conjugation U := by
  have hb (M : Sq (T × T)) (c : ℂ) : bend (c • M) = c • bend M := rfl
  rw [← bend_realigned, ← hb, hu, gateOf, bend_kron]
  apply super_ext
  intro X
  rw [conjugation_apply, act_kron, transpose_transpose]

variable [Nonempty T]

theorem action (X : Sq T) :
    act P X = ((Fintype.card T : ℂ)⁻¹ * ((U⁻¹).val * X).trace) • U.val := by
  have hd : (Fintype.card T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hh : (Fintype.card T : ℂ) • P = uncouple (gateOf U) := congrArg uncouple hu
  conv_lhs => arg 1; rw [← inv_smul_smul₀ hd P, hh]
  rw [act_scaled, act_uncouple, smul_smul]

theorem fixes : act P U.val = U.val := by
  have hd : (Fintype.card T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hu.action, Units.inv_mul, Matrix.trace_one, inv_mul_cancel₀ hd, one_smul]

theorem commute (hv : LineRep Q V) (hc : shuffle P * Q = Q * shuffle P) :
    Commute (ray U) (ray V) := by
  have hh : conjugation U * Q = Q * conjugation U := by
    rw [← hu.conjugates, Matrix.smul_mul, Matrix.mul_smul, hc]
  have he : ∃ c : ℂ, (U * V * U⁻¹).val = c • V.val := by
    have h₀ := congrArg (fun M => act M V.val) hh
    rw [act_mul, act_mul, hv.fixes, hv.action, conjugation_apply] at h₀
    exact ⟨_, h₀⟩
  obtain ⟨c, he⟩ := he
  have hn : c ≠ 0 := fun h => (U * V * U⁻¹).ne_zero (he.trans (by rw [h, zero_smul]))
  have hr : ray (U * V * U⁻¹) = ray V :=
    ray_eq.mpr ⟨Units.mk0 c hn, Units.ext (by rw [scale_val_mul]; exact he)⟩
  rw [map_mul, map_mul, map_inv, mul_inv_eq_iff_eq_mul] at hr
  exact hr

end LineRep

theorem lines_span [Nonempty T] {I : Type} [Fintype I] {M : I → Super T T}
    {U : I → RayMatrix T} (hu : ∀ i, LineRep (M i) (U i)) (hs : ∑ i, M i = 1) :
    Submodule.span ℂ (Set.range fun i => (U i).val) = ⊤ := by
  apply eq_top_iff.mpr
  intro X _
  have he : X = ∑ i, act (M i) X := by rw [← sum_act, hs, act_one]
  rw [he]
  apply Submodule.sum_mem
  intro i _
  rw [(hu i).action]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end
end Holant.Measurement
