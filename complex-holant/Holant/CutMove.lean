import Holant.SupportedDelta

/-! # The polynomial supported test under simultaneous similarity -/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Interaction
open Classical

variable {A : Type} [Fintype A] [DecidableEq A] {U R : Sq A}

theorem passes_sim (h : R*U = 1) (P : Sq A) (M : Sq (A × A)) (n : ℕ) :
    passes n (R*P*U) ((R ⊗ₖ R)*M*(U ⊗ₖ U)) → passes n P M := by
  let L := R ⊗ₖ R
  let J := U ⊗ₖ U
  have ht : L*J = 1 := by rw [show L = _ from rfl,show J = _ from rfl,← mul_kronecker_mul,h,one_kronecker_one]
  have hl := mul_eq_one_comm.mp ht
  have hv : ((R*P*U) ⊗ₖ (R*P*U)) = L*(P ⊗ₖ P)*J := by
    rw [mul_kronecker_mul,mul_kronecker_mul]
  have he (X Y : Sq (A × A)) : L*X*J * (L*Y*J) = L*(X*Y)*J := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ J,hl,Matrix.mul_one,
      Matrix.mul_assoc L]
  have hc : cut (R*P*U) (L*M*J) = L * cut P M * J := by
    rw [cut,hv,he,he,cut]
  have hf : complete (R*P*U) (L*M*J) = L * complete P M * J := by
    rw [complete,hc,hv,complete,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,
      Matrix.mul_one,ht]
  intro f hu
  have hL : IsUnit L := (isUnit_iff_isUnit_det _).mpr (isUnit_det_of_right_inverse ht)
  have hJ : IsUnit J := (isUnit_iff_isUnit_det _).mpr (isUnit_det_of_left_inverse ht)
  have hd : delta ((cut (R*P*U) (L*M*J))^n) = 0 := f (hf.symm ▸ ((hL.mul hu).mul hJ))
  rw [hc,show L = R ⊗ₖ R from rfl,show J = U ⊗ₖ U from rfl,
    delta_pow_sim (mul_eq_one_comm.mp h) (mul_eq_one_comm.mp h)] at hd
  exact hd

theorem passes_iff_eq (P : Sq A) (M : Sq (A × A)) (n : ℕ) :
    passes n P M ↔ (complete P M).det * delta ((cut P M)^n) = 0 := by
  rw [passes,isUnit_iff_isUnit_det,isUnit_iff_ne_zero,mul_eq_zero]
  tauto

end Holant.Interaction
