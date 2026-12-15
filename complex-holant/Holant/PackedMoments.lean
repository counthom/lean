import Holant.PackedActions
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Infinitesimal action in dependent tensor coordinates -/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Layout
open Classical Replica Residual

variable {A I : Type} {W : I → Type} {w : ∀ i, Bundle (W i)}

def perturb (M : ArrayM) (t : ℂ) : Action :=
  fun s b => 1 + t • (if b then M s else -(M s)ᵀ)

theorem at_zero (M : ArrayM) (a : Bundle A) :
    action (perturb M 0) a = 1 := by
  induction a with
  | empty => ext; simp [action,one_apply]
  | atom => ext; simp [action,perturb,one_apply]
  | pair a b ha hb =>
    rw [action,ha,hb,one_kronecker_one]
    ext i j; by_cases h : i = j <;> simp [one_apply,h]

theorem action_deriv (M : ArrayM) (a : Bundle A) (x y : A) :
    HasDerivAt (fun t => action (perturb M t) a x y) (localSum M a x y) 0 := by
  induction a with
  | empty => exact hasDerivAt_const _ _
  | @atom I n s _ _ =>
    let z := localSum M (Bundle.atom I n s) x y
    have e : HasDerivAt (fun t : ℂ => (1 : Sq I) x y + t * z) z 0 := by
      simpa using ((hasDerivAt_id' (0 : ℂ)).mul_const z).const_add ((1 : Sq I) x y)
    cases s <;> exact e
  | pair a b ha hb =>
    have h := (ha x.1 y.1).fun_mul (hb x.2 y.2)
    rw [at_zero,at_zero] at h
    exact h

variable [Fintype I] [∀ i, Fintype (W i)] [DecidableEq I] [∀ i, DecidableEq (W i)]

theorem Packing.local_eq (p : Packing w) (M : ArrayM) :
    (localSum M p.slots).submatrix p.place p.place =
      ∑ i, axis i (localSum M (w i)) := by
  ext x y
  have h := action_deriv M p.slots (p.place x) (p.place y)
  simp_rw [p.action_eq] at h
  have e := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun i t => action (perturb M t) (w i) (x i) (y i))
    (f' := fun i => localSum M (w i) (x i) (y i)) (fun i _ => action_deriv M (w i) _ _)
  rw [submatrix_apply,h.unique e,Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := axis_across (fun j => (1 : Sq (W j))) i (localSum M (w i)) x y
  rw [across_one,Matrix.mul_one,Matrix.mul_one] at hi
  rw [hi,smul_eq_mul,mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [at_zero]
  by_cases e : x j = y j <;> simp [one_apply,e]

end Holant.Layout
