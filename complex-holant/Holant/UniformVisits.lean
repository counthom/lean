import Holant.UniformCost
import Holant.UniformStart

/-! # The sum of the numbers of edge visits controls every divisor and the number of paths -/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement Layout Reversed
variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q : Port}
    {ps qs rs xs ys : List Port} {ls ms ns : List LineType} {d : ℕ}
variable {X : Type} [Fintype X] {D : Diagram X} {m n a b : ℕ}
open Compression Network Network.Faces

namespace UniformProgram
variable [DecidableEq X]
variable {p : UniformProgram k Γ ps ls d} {u : Diagram.Expansion k p.finish X}

set_option maxHeartbeats 1000000 in
theorem Runs.cost (h : Runs k p D m u) (l : p.peak ≤ a) :
    u.Cost a (visits d (Fintype.card D.E)) := by
  have pos := p.positive.trans_le l
  induction h with
  | leaf s e h deg y t g w =>
    rw [visits_zero]
    exact w.cost (fun i => sizes h l i)
  | split s left right fork next h deg y t g z chosen legal growth call ih =>
    rw [visits_succ]
    have w : next.peak ≤ a := (le_max_right _ _).trans l
    exact (ih w).more pos ((visits_child growth.1).trans (Nat.le_add_right _ _))
  | measure s positive len code batch bound inventory next h deg y t g v selected r f calls ih =>
    rw [visits_succ]
    have w : next.peak ≤ a := (le_max_right _ _).trans l
    have q := sizes h ((le_max_left _ _).trans l)
    refine Diagram.Expansion.join_cost _ _ (Schedule.Placement.trace_ways r q)
      (fun i => Schedule.Placement.factors r q pos (r.traceIndex i)) (fun i => ?_)
    exact (ih i w).more pos (visits_child (Schedule.Placement.child_edges r (r.traceIndex i)))

variable {p : UniformProgram k Γ ps [] d} {u : Diagram.Expansion k p.finish X}

theorem Computes.cost (h : p.Computes D m u) :
    u.Cost p.peak (visits d (Fintype.card D.E)) := by
  obtain ⟨_,_,_,_,z⟩ := h
  rcases z with ⟨_,rfl⟩|⟨_,_,_,_,r,_⟩
  · exact Diagram.Expansion.cost_empty
  exact r.cost le_rfl

end UniformProgram
end Holant.Tower
