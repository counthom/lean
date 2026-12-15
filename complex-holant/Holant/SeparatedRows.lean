import Holant.ExposedLeaf

/-!
# Recovering each word from the other slots

When distinct words differ at two or more slots, deleting one slot
still leaves orthogonal supports. This applies when a common label
is recorded on both strands of a split.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Network
open Classical Replica Residual Compression

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k k' : Subfield ℂ} {Γ Δ : Menu} {x y : Data R N}

def Separated (N : X → Node R) :=
  ∀ i j t u, t ≠ u → ∃ k, k ≠ j ∧ (N i).sector t k ≠ (N i).sector u k

variable {i : X} {t u : (N i).label.ι}

omit [Fintype E] [Fintype X] in
theorem except_frame (N : X → Node R) (i : X) (t : (N i).label.ι) (j : (N i).I) :
    Frame (exceptAt (target R N i t) j) :=
  across_frame (fun k => (R ((N i).edge k.val)).sectors.frame_target _ _)

omit [Fintype E] [Fintype X] in
theorem Separated.orthogonal (h : Separated N) (j : (N i).I) (e : t ≠ u) :
    (exceptAt (target R N i t) j)ᴴ * exceptAt (target R N i u) j = 0 := by
  obtain ⟨k,hk,g⟩ := h i j t u e
  have a : (target R N i t k)ᴴ * target R N i u k = 0 := off_target _ g _
  rw [exceptAt,exceptAt,across_adjoint,across_mul]
  ext b d
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨k,hk⟩ : Neighbour j))
    (congrArg (fun M => M (b ⟨k,hk⟩) (d ⟨k,hk⟩)) a)

theorem Separated.extract (h : Separated N) (y : Data R N) (i : X) (j : (N i).I)
    (t : (N i).label.ι) :
    rowAt (tensor (assemble y) i) j * (exceptAt (target R N i t) j)ᵀᴴ =
      target R N i t j * rowAt (row R N y i t) j := by
  rw [assemble,tensor_pack,rowAt_sum,Matrix.sum_mul,Finset.sum_eq_single t]
  · have g := (except_frame N i t j).rightInverse
    rw [full,row_frame,Matrix.mul_assoc,show (exceptAt (target R N i t) j)ᵀ *
      (exceptAt (target R N i t) j)ᵀᴴ = 1 from g,Matrix.mul_one]
  · intro u _ e
    have r : (exceptAt (target R N i u) j)ᵀ * (exceptAt (target R N i t) j)ᵀᴴ = 0 := by
      have g := congrArg Matrix.transpose (h.orthogonal j (Ne.symm e))
      rw [transpose_mul,transpose_zero] at g
      exact g
    rw [full,row_frame,Matrix.mul_assoc,r,Matrix.mul_zero]
  · simp

theorem Separated.gram (h : Separated N) (y : Data R N) (i : X) (j : (N i).I) :
    slotGram (tensor (assemble y) i) j = ∑ t, extendBy (target R N i t j)
      (slotGram (row R N y i t) j) := by
  have g : rowAt (tensor (assemble y) i) j = ∑ t, rowAt (full R N y i t) j := by
    rw [assemble,tensor_pack,rowAt_sum]
  unfold slotGram
  conv_lhs => rhs; rw [g,conjTranspose_sum]
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [full,row_frame,conjTranspose_mul,← Matrix.mul_assoc,h.extract,conjTranspose_mul]
  simp only [extendBy,Matrix.mul_assoc]

end Holant.Layout.Network
