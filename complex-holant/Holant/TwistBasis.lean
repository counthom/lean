import Holant.Mode
import Holant.TwistDifference

/-! # The matrix coefficients surviving the fixed symmetries -/

open Matrix
noncomputable section
namespace Holant.Measurement.RaySystem
open Classical
variable {G D : Type} [CommGroup G] [Fintype G] [Fintype D] [DecidableEq D]
  (P : RaySystem G D) [Nonempty D]

def pairing : Pairing G where
  χ x y := (P.omega x y : ℂ)
  mul_left x y z := by rw [P.omega_mul_left,Units.val_mul]
  mul_right x y z := by rw [P.omega_mul_right,Units.val_mul]
  one_left y := by rw [P.omega_one_left,Units.val_one]
  one_right x := by rw [P.omega_one_right,Units.val_one]
  left_kernel _ h := P.kernel_left fun y => Units.ext (h y)
  right_kernel _ h := P.kernel_right fun y => Units.ext (h y)

omit [Nonempty D] in
theorem conjugate_letter (x y : G) :
    (P.U x).val * (P.U y).val * ((P.U x)⁻¹).val = (P.omega x y : ℂ) • (P.U y).val := by
  rw [← Units.val_mul,← Units.val_mul,P.twist,mul_assoc,mul_inv_cancel_right,scale_val_mul]

theorem coefficients {A : Sq D} {a : G → ℂ} (e : ∑ y, a y • (P.U y).val = A)
    {x : G} (m : Commute (P.U x).val A) (y : G) (n : a y ≠ 0) : P.pairing.χ x y = 1 := by
  have t : (P.U x).val * A * ((P.U x)⁻¹).val = A := by
    rw [m.eq,Matrix.mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,Matrix.mul_one]
  rw [← e,Matrix.mul_sum,Matrix.sum_mul] at t
  simp only [Matrix.mul_smul,Matrix.smul_mul,P.conjugate_letter,smul_smul] at t
  have g : ∑ b, (a b * (P.omega x b : ℂ) - a b) • (P.U b).val = 0 := by
    simp only [sub_smul,Finset.sum_sub_distrib,t,sub_self]
  exact mul_left_cancel₀ n ((sub_eq_zero.mp
    (Fintype.linearIndependent_iff.mp P.independent _ g y)).trans (mul_one _).symm)

end Holant.Measurement.RaySystem
