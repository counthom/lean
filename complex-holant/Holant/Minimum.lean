import Holant.Changes
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A simultaneous norm minimum is balanced

Test the minimum along a signed diagonal scaling after any compact
coordinate change. The derivative is twice the signed weight sum.
-/

open Matrix
noncomputable section
namespace Holant.Replica
open Classical

def normSum (t : Table) := ∑ i, ‖t.val i‖ ^ 2

def Minimum (Γ : Menu) : Prop := ∀ g : Change, radius Γ ≤ radius (g.menu Γ)

variable (Γ : Menu)

theorem radius_eq : radius Γ = (Γ.map normSum).sum := by
  rw [radius,EuclideanSpace.norm_sq_eq,Fintype.sum_sigma]
  conv_rhs => arg 1; arg 2; rw [← List.ofFn_get Γ]
  rw [List.map_ofFn,List.sum_ofFn]
  simp only [Function.comp_apply,normSum,tuple_one]

theorem radius_map (g : Change) :
    radius (g.menu Γ) = ∑ i : Positions Γ, ‖g.apply (Γ.get i.1) i.2‖ ^ 2 := by
  rw [radius_eq,Change.menu,List.map_map,Fintype.sum_sigma]
  conv_lhs => arg 1; arg 2; rw [← List.ofFn_get Γ]
  rw [List.map_ofFn,List.sum_ofFn]
  rfl

theorem radius_dilate (u : GroupU) (t : Angles) (r : ℝ) :
    radius (((Change.dilate t r).comp (.compact u)).menu Γ) =
      ∑ i, mass Γ u i * Real.exp (r * (2 * theta Γ t i)) := by
  rw [radius_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Change.apply,Change.matrix_comp,Change.compact_matrix,← mulVec_mulVec,Change.dilate_vec,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,mul_pow]
  unfold theta mass
  simp only [tuple,WithLp.ofLp_toLp,drive]
  rw [sq (Real.exp _),← Real.exp_add,show ∀ x : ℝ, r*x + r*x = r*(2*x) by intro x; ring,mul_comm]

theorem exp_deriv {I : Type} [Fintype I] (w t : I → ℝ) :
    HasDerivAt (fun r : ℝ => ∑ i, w i * Real.exp (r * (2 * t i)))
      (2 * ∑ i, w i * t i) 0 := by
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  convert (((hasDerivAt_id' (0:ℝ)).mul_const (2*t i)).exp.const_mul (w i)) using 1
  simp
  ring

theorem Minimum.balance {Γ : Menu} (h : Minimum Γ) : BalancedList Γ := by
  intro u t
  let f (r : ℝ) := ∑ i, mass Γ u i * Real.exp (r * (2 * theta Γ t i))
  have hl : IsLocalMin f 0 := by
    refine Filter.Eventually.of_forall fun r => ?_
    have he := h ((Change.dilate t r).comp (.compact u))
    rw [radius_dilate] at he
    simpa [f,mass_sum] using he
  have he := hl.hasDerivAt_eq_zero (exp_deriv (mass Γ u) (theta Γ t))
  exact (mul_eq_zero.mp he).resolve_left (by norm_num)

end Holant.Replica
