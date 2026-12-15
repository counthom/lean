import Holant.InputFull

/-!
# Isometric enlargement preserves the value of the closed graph

The calculation is edge by edge after the vertex sums are expanded.
It does not require the two endpoints to lie at different vertices.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Compression
open Classical Replica Residual Network

variable {E X : Type} [Fintype E] [Fintype X] {W V : E → Tower.Port} {G : X → Ports E}
    {k : Subfield ℂ} {Γ Δ : Menu} {x y : State W G}
variable {c : Closed G} {F : Rect W V}

abbrev Closed.asGraph (c : Closed G) (W : E → Tower.Port) :
    Network.Closed (edges W) (nodes W G) := c

abbrev Config (V : E → Tower.Port) (G : X → Ports E) := ∀ i j, rowSpace V G i j

def coordsAt (c : Closed G) (t : Config V G) :=
  read (T := fun e => (V e).ι) c (fun p => t p.1 p.2)

omit [Fintype E] [Fintype X] in
theorem profile_eq (c : Closed G) (D : Ops W V) (t : Config V G) (z : E × Bool) :
    (c.asGraph W).profile (vectors (U := rowSpace V G) (atPorts D G) t) z =
      fun a => D z.1 z.2 a (coordsAt c t z) := by
  obtain ⟨p,rfl⟩ := c.surjective z
  have e := (c.asGraph W).byEdge_apply (D := fun e => (W e).ι → ℂ)
    (vectors (U := rowSpace V G) (atPorts D G) t) p
  apply e.trans
  erw [coordsAt,read_at (T := fun e => (V e).ι)]
  rfl

theorem pushed_value (c : Closed G) (D : Ops W V) (z : State V G) :
    closedValue (push D z) =
    ∑ t : Config V G, (∏ i, tensor z i (t i)) *
      ∏ e, ((D e true)ᵀ * D e false) (coordsAt c t (e,true)) (coordsAt c t (e,false)) := by
  rw [closedValue,push,tensor_pack,(c.asGraph W).expand (U := rowSpace V G)]
  refine Finset.sum_congr rfl fun t _ => congrArg (_ * ·) ?_
  unfold Network.Closed.bonds
  apply Finset.prod_congr rfl
  intro e _
  rw [profile_eq,profile_eq]
  rfl

theorem push_isometry (c : Closed G) (D : Ops W V) (z : State V G)
    (h : ∀ e, (D e true)ᵀ * D e false = 1) : closedValue (push D z) = closedValue z := by
  have g := pushed_value c (W := V) (fun _ _ => 1) z
  rw [push_id] at g
  rw [pushed_value c D,g]
  simp only [h,transpose_one,Matrix.one_mul]

theorem Supports.value (h : Supports c y F) : closedValue (project F y) = closedValue y := by
  have r := push_isometry c (liftFrames F) (project F y) (fun e => (h.frame e).rightInverse)
  rw [h.expand] at r
  exact r.symm

end Holant.Layout.Compression
