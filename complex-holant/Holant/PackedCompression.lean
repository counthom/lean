import Holant.PackedMoments
import Holant.TagDual

/-!
# Compressing an observable before or after packing
-/

open Matrix
noncomputable section
namespace Holant.Layout
open Classical Replica Residual Function

variable {I : Type} [Fintype I] [DecidableEq I] {U W : I → Type}
    [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] [∀ i, DecidableEq (U i)]
    {u : ∀ i, Bundle (U i)} {w : ∀ i, Bundle (W i)}

omit [∀ i, DecidableEq (U i)] in
theorem axis_tensor (i : I) (M : Sq (W i)) :
    axis i M = across (update (fun j => (1 : Sq (W j))) i M) := by
  ext x y
  have h := axis_across (fun j => (1 : Sq (W j))) i M x y
  rw [across_one,Matrix.mul_one,Matrix.mul_one] at h
  rw [h,across,of_apply,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),update_self]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun j hj => by
    rw [update_of_ne (Finset.mem_erase.mp hj).1])

variable [∀ i, Fintype (U i)] {L : ∀ i, Matrix (W i) (U i) ℂ}

theorem axis_cut (l : ∀ i, Frame (L i)) (i : I) (M : Sq (W i)) :
    restrictGate (across L) (axis i M) = axis i (restrictGate (L i) M) := by
  rw [restrictGate,axis_tensor,axis_tensor,across_adjoint,across_mul,across_mul]
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    rw [update_self,update_self,restrictGate]
  rw [update_of_ne h,update_of_ne h,Matrix.mul_one,(l j).eq]

def Packing.lift (p : Packing w) (q : Packing u) (L : ∀ i, Matrix (W i) (U i) ℂ) :=
  (across L).submatrix p.place.symm q.place.symm

theorem Packing.cut (p : Packing w) (q : Packing u) (l : ∀ i, Frame (L i))
    {M N : ArrayM} (h : ∀ i, restrictGate (L i) (localSum M (w i)) = localSum N (u i)) :
    restrictGate (p.lift q L) (localSum M p.slots) = localSum N q.slots := by
  have t := p.local_eq M
  have z := q.local_eq N
  have he : restrictGate (across L) ((localSum M p.slots).submatrix p.place p.place) =
      (localSum N q.slots).submatrix q.place q.place := by
    rw [t,z,restrictGate,Matrix.mul_sum,Matrix.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (axis_cut l i _).trans (congrArg (axis i) (h i))
  have g := congrArg (fun T => T.submatrix q.place.symm q.place.symm) he
  simp only [restrictGate,← Matrix.submatrix_mul_equiv _ _ _ p.place.symm _,
    submatrix_submatrix,Equiv.self_comp_symm,submatrix_id_id] at g
  rw [lift,restrictGate,conjTranspose_submatrix]
  exact g

end Holant.Layout
