import Holant.StageReserve

/-! # Executing a whole measurement stage on any legal input -/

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
variable {s ls D} (a : Placement s ls D ns)

abbrev Step (m : ℕ) :=
  Round (q := s.measuredAt) s.device (s.whichDevice ls D) (S := a.wires)
    (s.slots_closed ls D) (s.orderedState ls D) a.basis qs ns m

set_option maxHeartbeats 850000 in
theorem step [IsAlgClosed k] [ConjField k] (hg : Γ.over k) (hq : NoQ k Γ)
    (w : Inventory s ls ns) (h : Diagram.Input k Γ ps ls D) (d : ∀ i, D.arity i ≤ m) :
    Nonempty (a.Step m) :=
  Network.Faces.round (G := s.slots ls D) (S := a.wires) (x := s.orderedState ls D) (f := a.basis) (ps := qs) (ls := ns) (m := m) (q := s.measuredAt) s.device (s.whichDevice ls D)
    hg hq (s.device_wide ls D) (s.ordered_available ls D h) a.safe (a.next w) d
      (s.slots_closed ls D)

variable {a} (r : a.Step m)

theorem scalar :
    D.scalar = ∑ i : r.Passed, (r.child i).scalar / r.divisor i :=
  (s.ordered_value ls D).symm.trans r.value

theorem child_edges (i : r.Passed) :
    Fintype.card (r.child i).E ≤ 2 * Fintype.card D.E := by
  rw [Fintype.card_congr (s.sortEdges ls D)]
  exact (r.children _ _ i.property).edges

theorem child_arity (i : r.Passed) (j : X) :
    (r.child i).arity j ≤ 2 * (Pairs.capacity s.Kind m * m) := r.arity i j

omit [DecidableEq X] in
theorem support_edges :
    Fintype.card (s.Hits ls D ⊕ (J ⊕ J) × s.Rest ls D) ≤
      Fintype.card (J ⊕ J) * Fintype.card D.E := by
  rw [Fintype.card_congr (s.sortEdges ls D),Fintype.card_sum,Fintype.card_prod,
    Fintype.card_sum (α := s.Hits ls D),Nat.mul_add]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ Fintype.card_pos) _

end Placement
end Schedule
end Holant.Tower
