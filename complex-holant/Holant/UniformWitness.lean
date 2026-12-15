import Holant.TraceWitness
import Holant.UniformSupport

/-! # Each passing joint support test gives a nonvanishing assignment and fixed cut units -/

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
variable {m : ℕ} {ls : List LineType} {ps : List Port} {f : FramesAt S}
open Measurement.Closing

namespace PowerTable
variable {g t} (r : PowerTable g t c x) (a : Choices g t) (b : Sections S)

theorem witness (h : r.traceTest a b ≠ 0) :
    ∃ l : readings g t a,
      let u := powerChoice g t r.labels a b l
      r.reader.Accepts u ∧ r.reader.entry u ≠ 0 ∧
        (asClosed r.labels (Sheets.closed _ c)).Match u ∧
        FixedUnits (alignedData g t (identityOps S) r.labels r.state) u := by
  obtain ⟨l,_,hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have v := hl
  rw [r.reader.exact_entry] at v
  have m := (r.reader.accepts_iff _).mpr v
  exact ⟨l,m,hl,r.reader.units m⟩

end PowerTable
end Holant.Layout.Network.Faces
