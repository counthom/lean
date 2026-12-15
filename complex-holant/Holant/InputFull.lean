import Holant.InputSupport

/-! # The projected minimum gives full cuts on the smaller wires -/

open Matrix
noncomputable section
namespace Holant.Layout.Compression
open Classical Replica Residual Network

variable {E X : Type} [Fintype E] [Fintype X] {W V : E → Tower.Port} {G : X → Ports E}
    {k : Subfield ℂ} {Γ Δ : Menu} {x y : State W G}
variable {c : Closed G} {F : Rect W V}

theorem Supports.invertible (h : Supports c y F) (e : E) (s : Bool) :
    IsUnit (marginal c (project F y) (e,s)) := by
  have g : IsUnit (marginal c (project F y) (e,true)) := by
    rw [h.marginal_project]
    exact h.unit e
  cases s
  · rw [← isUnit_transpose,← (balance_iff c _).mp h.balanced_project]
    exact g
  exact g

theorem Balanced.full_cuts (h : Balanced y) (c : Closed G)
    (u : ∀ e s, IsUnit (marginal c y (e,s))) : FullCuts y := by
  intro i j s
  obtain rfl : s = () := Subsingleton.elim _ _
  have g := h.reverse (row_draw y i () j)
  rw [Bundle.dual_pair] at g
  have f := close_span (x := y) (i := i) (j := j) () (Replica.Space.perm (.comm _ _) g)
  change cutRow y i j * (cutRow y i j)ᴴ ∈ returnSpan y i j () at f
  apply Returns.of_unit f
  rw [cut_marginal c]
  exact u _ _

theorem Supports.full (h : Supports c y F) : FullCuts (project F y) :=
  h.balanced_project.full_cuts c h.invertible

theorem Supports.source {z : State V G} (h : Supports c y F) (t : Limit z (project F y)) :
    FullCuts z :=
  fun i j s => Returns.lift (h.full i j s) t

end Holant.Layout.Compression
