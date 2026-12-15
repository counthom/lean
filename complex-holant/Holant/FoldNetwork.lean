import Holant.GraphPassage

/-!
# Summing independent local labels

The sum of the new words at each vertex recovers one tensor with
unseparated slots. Every change of the individual sectors acts on
this sum by one invertible change per old edge.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Network
open Classical Replica Residual Compression

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k k' : Subfield ℂ} {Γ Δ : Menu} {x y : Data R N}

abbrev physicalTypes (R : E → Edge) := fun e => (R e).port

abbrev layout (N : X → Node R) (i : X) : Compression.Ports E where
  I := (N i).I
  edge := (N i).edge
  sign := (N i).sign

abbrev Collapsed (R : E → Edge) (N : X → Node R) :=
  State (physicalTypes R) (layout N)

def collapse (x : Data R N) : Collapsed R N :=
  pack _ _ (fun i => ∑ t, original R N x i t)

def assemble (x : Data R N) : Collapsed R N :=
  pack _ _ (fun i => ∑ t, full R N x i t)

theorem inverse_tags (R : E → Edge) (N : X → Node R) (f : Change) :
    ∃ h : Change, ∀ e s, h.matrix ((tag (physicalTypes R) e).side s) *
      f.matrix ((large R N e).side s) = 1 := by
  obtain ⟨h,p,n⟩ := realize (V := physicalTypes R)
    (U := fun e => (f.matrix (large R N e).dual)ᵀ)
    (T := fun e => f.matrix (large R N e)) (fun e => mul_eq_one_comm.mp (f.cancel _))
  refine ⟨h,fun e s => ?_⟩
  cases s
  · rw [Bundle.side_f,Bundle.side_f,n]
    exact f.dual _
  rw [Bundle.side_t,Bundle.side_t,p]
  exact f.cancel _

theorem assemble_change (x : Data R N) (g : Change) :
    ∃ h, actOn (wires (physicalTypes R) (layout N)) (collapse x) h =
      assemble (actOn (Vertex.wire (vertices R N)) x g) := by
  obtain ⟨f,_,_,e⟩ := rotate R N g
  obtain ⟨h,u⟩ := inverse_tags R N f
  have r (i : X) (t : (N i).label.ι) (j : (N i).I) :
      h.matrix (site (physicalTypes R) (layout N) i j) * source R N i t j =
        target R N i t j * g.matrix (word R N i t j) := by
    have m := e ((N i).edge j) ((N i).sector t j) ((N i).sign j)
    unfold source
    rw [← m,← Matrix.mul_assoc,← Matrix.mul_assoc]
    have w := u ((N i).edge j) ((N i).sign j)
    change h.matrix (site (physicalTypes R) (layout N) i j) * _ = _ at w
    rw [w,Matrix.one_mul]
  refine ⟨h,state_ext fun i => ?_⟩
  rw [site_move,collapse,assemble,tensor_pack,tensor_pack,mulVec_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [full,original,row_move,mulVec_mulVec,mulVec_mulVec,across_mul,across_mul]
  exact congrArg (fun A => across A *ᵥ row R N x i t) (funext (r i t))

end Holant.Layout.Network
