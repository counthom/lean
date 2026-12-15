import Holant.UniformBranch

/-! # The actual support graph and the auxiliary graphs before recording -/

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

abbrev aligned : Diagram X :=
  ⟨_,_,_,Sheets.closed _ (s.slots_closed ls D),r.tests.state⟩

abbrev paired (i : Choices (q := s.measuredAt) s.device (s.whichDevice ls D)) : Diagram X :=
  ⟨_,_,_,(s.slots_closed ls D).collect (r.pairs i).plan.group,(r.pairs i).state⟩

def intermediate (P : Diagram X → Prop) : Prop :=
  P (aligned r) ∧ (∀ i, P (paired r i)) ∧ ∀ i j, P ((r.pairs i).unrecorded j a.basis)

theorem aligned_arity (x : X) : (aligned r).arity x ≤ Fintype.card (J ⊕ J) * m :=
  (Sheets.arity (K := J ⊕ J) (s.slots ls D) x).trans
    (Nat.mul_le_mul_left _ (r.degree x))

theorem paired_arity (i : Choices (q := s.measuredAt) s.device (s.whichDevice ls D)) (x : X) :
    (paired r i).arity x ≤ Pairs.capacity s.Kind m * m :=
  r.degree.collect (r.pairs i).plan.small x

theorem paired_edges (i : Choices (q := s.measuredAt) s.device (s.whichDevice ls D)) :
    Fintype.card (paired r i).E = Fintype.card D.E :=
  (Fintype.card_congr (s.sortEdges ls D)).symm

theorem inspect {P : Diagram X → Prop}
    (l : ∀ F : Diagram X, Fintype.card F.E ≤ Fintype.card (J ⊕ J) * Fintype.card D.E →
      (∀ j, F.arity j ≤ Fintype.card (J ⊕ J) * m) → P F)
    (b : ∀ F : Diagram X, Fintype.card F.E ≤ Fintype.card D.E →
      (∀ j, F.arity j ≤ Pairs.capacity s.Kind m * m) → P F) :
    intermediate r P :=
  ⟨l _ (support_edges (s := s) (ls := ls) (D := D)) (aligned_arity r),
   fun i => b _ (paired_edges r i).le (paired_arity r i),
   fun i _ => b _ (paired_edges r i).le (paired_arity r i)⟩

end Placement
end Schedule
end Holant.Tower
