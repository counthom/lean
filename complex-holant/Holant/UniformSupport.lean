import Holant.TraceReader
import Holant.JointAmount

/-! # A single common walk formula computes every joint support test -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Compression Tower Measurement Measurement.Device
open Residual.Scaling.Words
variable {Γ : Menu} {k : Subfield ℂ} {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {v : J → J ⊕ J → ℤ}
    {M I : Type} {q : I → Port}
    (g : ∀ j, Device k Γ (q j).wire v) (t : M → I)

variable {U X : Type} [Fintype M] [DecidableEq M] [Fintype U] [DecidableEq U] [Fintype X] {S : U → Edge}
    {G : X → Ports (M ⊕ U)} {x : State (oldInput q t (physicalTypes S)) G}
    {u : State (newInput g t (physicalTypes S)) (Sheets.portList (J ⊕ J) G)}
    {c : Compression.Closed G}
    {m : ℕ} {ls : List LineType} {ps : List Port} {f : FramesAt S}
open Measurement.Closing

namespace PowerTable
variable {g t} (r : PowerTable g t c x) (a : Choices g t) (b : Sections S)

/-- This reader is chosen once for the entire table. -/
def reader := r.evaluation.reader.some

def traceTest := ∑ l, r.reader.entry (powerChoice g t r.labels a b l)

theorem traceTest_eq : r.traceTest a b = r.test a b :=
  Finset.sum_congr rfl fun _ _ => r.reader.exact_entry _

theorem traceTest_power :
    r.traceTest a b = (pieceValue g t r.old a b x) ^ Fintype.card (J ⊕ J) :=
  (r.traceTest_eq a b).trans (r.powers a b)

theorem traceTest_passes :
    r.traceTest a b ≠ 0 ↔ pieceValue g t r.old a b x ≠ 0 := by
  rw [r.traceTest_eq,r.passes]

end PowerTable

namespace Round
variable [Fintype I] [DecidableEq I] [DecidableEq X]
variable {g t} (r : Round g t c x f ps ls m)

abbrev TracePassed :=
  {u : Choices g t × Sections S // r.tests.traceTest u.1 u.2 ≠ 0}

def traceIndex : r.TracePassed ≃ r.Passed where
  toFun i := ⟨i.val,by rw [← r.tests.traceTest_eq]; exact i.property⟩
  invFun i := ⟨i.val,by rw [r.tests.traceTest_eq]; exact i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem trace_value :
    closedValue x = ∑ i : r.TracePassed,
      (r.child (r.traceIndex i)).scalar / (r.amount (r.traceIndex i) : ℂ) := by
  rw [r.value,← r.traceIndex.sum_comp]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (_ / ·) (r.amount_cast (r.traceIndex i)).symm

end Round
end Holant.Layout.Network.Faces
