import Holant.UniformRuns

/-! # Exact evaluation of the resulting sum of walks -/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement Layout Reversed
variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q : Port}
    {ps qs rs xs ys : List Port} {ls ms ns : List LineType} {d : ℕ}
variable {X : Type} [Fintype X] {D : Diagram X} {m n : ℕ}
open Compression Network
open Network.Faces
def Diagram.Expansion.traceSum (u : Diagram.Expansion k Γ X) :=
  ∑ z : u.Terms, (u.leaf z.1).term z.2 / (u.divisor z.1 : ℂ)

theorem Diagram.Expansion.traceSum_eq (u : Diagram.Expansion k Γ X) : u.traceSum = u.value :=
  u.formula

namespace UniformProgram
variable [DecidableEq X]
variable {p : UniformProgram k Γ ps ls d} {u : Diagram.Expansion k p.finish X}

set_option maxHeartbeats 850000 in
theorem Runs.correct (h : Runs k p D m u) : u.value = D.scalar := by
  induction h with
  | @leaf _ _ _ _ _ s e D _ _ h a y t g w =>
    exact w.value_eq.trans (t.value D.closed)
  | @split _ _ _ _ _ _ _ _ _ _ s l r f next D _ _ h a y t g z chosen legal growth call ih =>
    exact ih.trans ((Strand.expand_value z D.G legal D.closed y).trans (t.value D.closed))
  | @measure _ _ _ _ _ _ _ _ _ _ _ _ _ s positive len code batch bound inventory next D _ h d y t g a selected r f calls ih =>
    refine (Diagram.Expansion.join_value (r.amount ∘ r.traceIndex) f).trans ?_
    refine Eq.trans ?_ ((Schedule.Placement.trace_scalar r).symm.trans (t.value D.closed))
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (· / (r.amount (r.traceIndex i) : ℂ)) (ih i)

theorem Runs.formula (h : Runs k p D m u) : u.traceSum = D.scalar :=
  u.traceSum_eq.trans h.correct

end UniformProgram
end Holant.Tower
