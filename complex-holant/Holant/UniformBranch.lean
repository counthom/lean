import Holant.UniformSupport
import Holant.UniformCapacity

/-! # Index the recursive calls using only the support walk table -/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement Layout Reversed
variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q : Port} {ls ms : List LineType}
variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {v : J → J ⊕ J → ℤ}
    {ps rs qs : List Port} {b : ℕ} (s : Schedule k Γ v ps rs qs b)
namespace Schedule
open Network.Faces
variable {ns : List LineType}
variable (ls : List LineType) {X : Type} [Fintype X] (D : Diagram X)
open Compression
variable [DecidableEq X] {m : ℕ}

namespace Placement
variable {s ls D} {a : Placement s ls D ns} (r : a.Step m)

theorem trace_scalar :
    D.scalar = ∑ i : r.TracePassed,
      (r.child (r.traceIndex i)).scalar / (r.amount (r.traceIndex i) : ℂ) :=
  (s.ordered_value ls D).symm.trans r.trace_value

theorem trace_ways {n : ℕ} (h : ∀ i, (D.W i).size ≤ n) :
    Fintype.card r.TracePassed ≤ n ^ Fintype.card D.E :=
  (Fintype.card_congr r.traceIndex).trans_le (ways r h)

end Placement
end Schedule
end Holant.Tower
