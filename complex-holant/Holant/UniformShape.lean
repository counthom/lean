import Holant.UniformRuns

/-! # Edge and arity bounds on every terminal diagram -/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement Layout Reversed
variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q : Port}
    {ps qs rs xs ys : List Port} {ls ms ns : List LineType} {d : ℕ}
variable {X : Type} [Fintype X] {D : Diagram X} {m n : ℕ}
open Compression Network
open Network.Faces
namespace UniformProgram
variable [DecidableEq X]
variable {p : UniformProgram k Γ ps ls d} {u : Diagram.Expansion k p.finish X}

private theorem double_bound {e f n : ℕ} (h : f ≤ 2 * e) :
    2 ^ n * f ≤ 2 ^ (n + 1) * e := by
  rw [pow_succ,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ h

set_option maxHeartbeats 850000 in
theorem Runs.shape (h : Runs k p D m u) :
    u.Shape (2 ^ d * Fintype.card D.E) (p.degree m) := by
  induction h with
  | leaf s e h a y t g w =>
    rw [pow_zero,one_mul]
    exact w.shape a
  | split s l r f next h a y t g z chosen legal growth call ih =>
    exact ih.more (double_bound growth.1)
  | measure s positive len code batch bound inventory next h d y t g a selected r f calls ih =>
    refine Diagram.Expansion.join_shape _ _ (fun i => ?_) (fun i => r.amount_pos (r.traceIndex i))
    exact (ih i).more (double_bound (Schedule.Placement.child_edges r (r.traceIndex i)))

end UniformProgram
end Holant.Tower
