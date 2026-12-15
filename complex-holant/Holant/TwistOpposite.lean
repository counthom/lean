import Holant.TwistEqual
import Holant.PhaseMatching

/-!
# Opposite wires with independently chosen line ends

The two halves of the projector can have different labels. This
distinction is essential before matching the half-edges of a lift.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Measurement.Closing
open Classical Residual

variable {E A : Type} [Fintype E] [DecidableEq E] {V : E → Type} [∀ i, Fintype (V i)]

def cross (X Y : Sq A) : Sq (A × A) :=
  Matrix.of fun x y => X x.1 x.2 * Y y.2 y.1

theorem cross_trace (T B : Open V) (X Y : ∀ i, Sq (V i)) :
    close (auxiliary T B) (fun i => cross (X i) (Y i)) =
      (T * (across X * Bᵀ * across Y)).trace := by
  rw [close_expand,← (bySide V).symm.sum_comp,Fintype.sum_prod_type,Matrix.trace]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e (s) :
      (∑ z, auxiliary T B ((bySide V).symm (a,s)) z *
        ∏ i, cross (X i) (Y i) (z i) ((bySide V).symm (a,s) i)) =
      ∑ b, ∑ r, T a b * B s r * (across X b r * across Y s a) := by
    rw [← (bySide V).symm.sum_comp,Fintype.sum_prod_type]
    simp only [auxiliary,submatrix_apply,Equiv.apply_symm_apply,kroneckerMap_apply,
      cross,of_apply,Finset.prod_mul_distrib]
    rfl
  simp_rw [e]
  rw [Finset.sum_comm,diag_apply,mul_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_apply,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [transpose_apply]
  ring

theorem scaled_cross (T B : Open V) (X Y : ∀ i, Sq (V i)) (c : E → ℂ) :
    close (auxiliary T B) (fun i => c i • cross (X i) (Y i)) =
      (∏ i, c i) * (T * (across X * Bᵀ * across Y)).trace := by
  rw [← cross_trace,close,close]
  have e : across (fun i => c i • cross (X i) (Y i)) =
      (∏ i, c i) • across (fun i => cross (X i) (Y i)) := by
    ext x y
    simp only [across,of_apply,Matrix.smul_apply,smul_eq_mul,Finset.prod_mul_distrib]
  rw [e,Matrix.mul_smul,trace_smul,smul_eq_mul]

end Holant.Measurement.Closing
