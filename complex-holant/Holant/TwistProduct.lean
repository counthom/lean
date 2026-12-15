import Holant.TwistExpansion
import Holant.ResidualAcross

/-! # Ray systems on a dependent product of sector spaces -/

open Matrix
noncomputable section
namespace Holant.Measurement.RaySystem
open Classical Residual
variable {E : Type} [Fintype E] [DecidableEq E] {G D : E → Type}
  [∀ i, CommGroup (G i)] [∀ i, Fintype (G i)] [∀ i, Fintype (D i)]
  [∀ i, DecidableEq (D i)] (P : ∀ i, RaySystem (G i) (D i))

def productUnit (U : ∀ i, RayMatrix (D i)) : RayMatrix (∀ i, D i) where
  val := across (fun i => (U i).val)
  inv := across (fun i => ((U i)⁻¹).val)
  val_inv := by
    rw [across_mul]
    simp only [← Units.val_mul,mul_inv_cancel,Units.val_one,across_one]
  inv_val := by
    rw [across_mul]
    simp only [← Units.val_mul,inv_mul_cancel,Units.val_one,across_one]

omit [DecidableEq E] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] in
theorem across_scale (z : E → ℂˣ) (M : ∀ i, Sq (D i)) :
    across (fun i => (z i : ℂ) • M i) = ((∏ i, z i : ℂˣ) : ℂ) • across M := by
  ext a b
  simp only [across,of_apply,Matrix.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,
    Units.coe_prod]

omit [∀ i, DecidableEq (D i)] in
theorem across_trace (M : ∀ i, Sq (D i)) :
    (across M).trace = ∏ i, (M i).trace := by
  simp only [Matrix.trace,diag_apply,across,of_apply]
  exact (Fintype.prod_sum (fun i j => M i j j)).symm

def assembled : RaySystem (∀ i, G i) (∀ i, D i) where
  U x := productUnit (fun i => (P i).U (x i))
  one := by
    apply Units.ext
    simp only [Pi.one_apply,RaySystem.one,productUnit,Units.val_one,across_one]
  projective x y := by
    refine ⟨∏ i, (P i).factor (x i) (y i),Units.ext ?_⟩
    rw [scale_val_mul,Units.val_mul]
    simp only [productUnit,across_mul,← Units.val_mul,RaySystem.mul,scale_val_mul,
      Pi.mul_apply,across_scale]
  trace_zero x h := by
    obtain ⟨i,n⟩ := Function.ne_iff.mp h
    rw [productUnit,across_trace]
    exact Finset.prod_eq_zero (Finset.mem_univ i) ((P i).trace_zero _ n)
  size := by simp only [Fintype.card_pi,RaySystem.size (P _),Finset.prod_pow]

end Holant.Measurement.RaySystem
