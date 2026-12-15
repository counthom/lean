import Holant.SingleTests

/-!
# Recovering the two supporting frames

The first contraction with a single opposite frame vector exposes any
column of the other frame. This gives downward transport of the block
condition through isometric inclusions.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.PairData
open Classical

variable {A B I : Type} [Fintype A] [Fintype B] (d : PairData A B)

theorem core_apply (M : Matrix I (d.d.left × d.d.right) ℂ) (i : I) (c : d.d.aux) :
    (M * d.core) i c = ∑ s, M i (d.d.row c s) * d.coeff c s := by
  simp only [core,mul_apply,of_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => by simp

theorem core_left (M : Matrix I d.d.left ℂ) (i : I) (c : d.d.aux) (s : d.d.S c.1) :
    ((M ⊗ₖ (1 : Sq d.d.right)) * d.core) (i,(d.d.row c s).2) c =
      M i (d.d.row c s).1 * d.coeff c s := by
  rcases c with ⟨x,u,v⟩
  rw [core_apply,Fintype.sum_eq_single s]
  · simp
  · intro j hj
    simp [one_apply,Shape.row,Ne.symm hj]

theorem core_right (M : Matrix I d.d.right ℂ) (i : I) (c : d.d.aux) (s : d.d.S c.1) :
    (((1 : Sq d.d.left) ⊗ₖ M) * d.core) ((d.d.row c s).1,i) c =
      M i (d.d.row c s).2 * d.coeff c s := by
  rcases c with ⟨x,u,v⟩
  rw [core_apply,Fintype.sum_eq_single s]
  · simp
  · intro j hj
    simp [one_apply,Shape.row,Ne.symm hj]

theorem fixes_mat {P : Sq (A × B)} (h : P * d.gate = d.gate) : P * d.mat = d.mat := by
  obtain ⟨T,ht⟩ := d.has_left_inverse
  have he : d.gate * Tᴴ = d.mat := by
    rw [gate,Matrix.mul_assoc,← conjTranspose_mul,ht,conjTranspose_one,Matrix.mul_one]
  rw [← he,← Matrix.mul_assoc,h]

theorem fixes_left [DecidableEq B] {M : Sq A}
    (h : (M ⊗ₖ (1 : Sq B)) * d.gate = d.gate) : M * d.L = d.L := by
  have g := congrArg (fun N => ((1 : Sq A) ⊗ₖ d.Rᴴ) * N) (d.fixes_mat h)
  simp only [mat,← Matrix.mul_assoc,← mul_kronecker_mul,Matrix.one_mul,
    d.right_frame.eq] at g
  ext i ⟨x,s,u⟩
  let c : d.d.aux := ⟨x,u,d.d.v₀ x⟩
  apply mul_right_cancel₀ (d.coeff_ne_zero c s)
  exact (d.core_left (M*d.L) i c s).symm.trans
    ((congrArg (fun N => N (i,(d.d.row c s).2) c) g).trans (d.core_left _ i c s))

theorem fixes_right [DecidableEq A] {M : Sq B}
    (h : ((1 : Sq A) ⊗ₖ M) * d.gate = d.gate) : M * d.R = d.R := by
  have g := congrArg (fun N => (d.Lᴴ ⊗ₖ (1 : Sq B)) * N) (d.fixes_mat h)
  simp only [mat,← Matrix.mul_assoc,← mul_kronecker_mul,Matrix.one_mul,
    d.left_frame.eq] at g
  ext i ⟨x,s,v⟩
  let c : d.d.aux := ⟨x,d.d.u₀ x,v⟩
  apply mul_right_cancel₀ (d.coeff_ne_zero c s)
  exact (d.core_right (M*d.R) i c s).symm.trans
    ((congrArg (fun N => N ((d.d.row c s).1,i) c) g).trans (d.core_right _ i c s))

end Holant.PairData
