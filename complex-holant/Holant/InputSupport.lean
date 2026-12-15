import Holant.InputActions

/-! # The two signed ends have conjugate support -/

open Matrix
noncomputable section
namespace Holant.Layout.Compression
open Classical Replica Residual Network

variable {E X : Type} [Fintype E] [Fintype X] {W V : E → Tower.Port} {G : X → Ports E}
    {k : Subfield ℂ} {Γ Δ : Menu} {x y : State W G}
variable {c : Closed G} {F : Rect W V}

theorem marginal_hermitian (c : Closed G) (y : State W G) (z : E × Bool) :
    (marginal c y z).IsHermitian := by
  obtain ⟨⟨i,j⟩,rfl⟩ := c.surjective z
  change IsHermitian (marginal c y ((G i).edge j,(G i).sign j))
  rw [marginal_at]
  rw [IsHermitian,slotGram,conjTranspose_mul,conjTranspose_conjTranspose]

theorem conjugate_iff (c : Closed G) (y : State W G) :
    Balanced y ↔ ∀ e, marginal c y (e,false) = bar (marginal c y (e,true)) := by
  rw [balance_iff c]
  simp only [bar,fun z => (marginal_hermitian c y z).eq]
  constructor
  · intro h e
    rw [h,transpose_transpose]
  intro h e
  rw [h,transpose_transpose]

structure Supports (c : Closed G) (y : State W G) (F : Rect W V) : Prop where
  balanced : Balanced y
  frame : ∀ e, Frame (F e)
  fixes : ∀ e, F e * (F e)ᴴ * marginal c y (e,true) = marginal c y (e,true)
  unit : ∀ e, IsUnit (restrictGate (F e) (marginal c y (e,true)))

theorem Supports.fixes_both (h : Supports c y F) (e : E) (s : Bool) :
    liftFrames F e s * (liftFrames F e s)ᴴ * marginal c y (e,s) = marginal c y (e,s) := by
  cases s
  · have g := congrArg bar (h.fixes e)
    rw [bar.mul,bar.mul,bar.adj] at g
    rw [(conjugate_iff c y).mp h.balanced e]
    exact g
  exact h.fixes e

theorem Supports.expand (h : Supports c y F) :
    push (liftFrames F) (project F y) = y := by
  apply state_ext
  intro i
  rw [tensor_push,tensor_project]
  apply unpack
  intro j
  have g := h.fixes_both ((G i).edge j) ((G i).sign j)
  rw [marginal_at] at g
  exact g

theorem marginal_push (c : Closed G) (z : State V G) (h : ∀ e, Frame (F e)) (p : E × Bool) :
    restrictGate (liftFrames F p.1 p.2) (marginal c (push (liftFrames F) z) p) =
      marginal c z p := by
  obtain ⟨⟨i,j⟩,rfl⟩ := c.surjective p
  simp only [atEdge,marginal_at,tensor_push]
  refine slotGram_restrict (L := atPorts (liftFrames F) G i) ?_ (tensor z i) j
  exact fun _ => lift_frame h _ _

theorem Supports.marginal_project (h : Supports c y F) (e : E) (s : Bool) :
    marginal c (project F y) (e,s) = restrictGate (liftFrames F e s) (marginal c y (e,s)) := by
  have g := marginal_push c (project F y) h.frame (e,s)
  rw [h.expand] at g
  exact g.symm

theorem Supports.balanced_project (h : Supports c y F) : Balanced (project F y) := by
  apply (conjugate_iff c _).mpr
  intro e
  rw [h.marginal_project,h.marginal_project,(conjugate_iff c y).mp h.balanced]
  exact bar.cut _ _

end Holant.Layout.Compression
