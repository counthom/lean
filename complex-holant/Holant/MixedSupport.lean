import Holant.MixedCuts

/-! # Fullness of all the non-line sectors of a mixed support graph -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Compression Tower Measurement Measurement.Device
open Residual.Scaling.Words
variable {Γ : Menu} {k : Subfield ℂ} {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {v : J → J ⊕ J → ℤ}
    {M I : Type} {q : I → Port}
    (g : ∀ j, Device k Γ (q j).wire v) (t : M → I)

variable {U X : Type} [Fintype M] [Fintype U] [Fintype X] {Q : U → Port}
    {G : X → Ports (M ⊕ U)} {x : State (oldInput q t Q) G}
    {u : State (newInput g t Q) (Sheets.portList (J ⊕ J) G)}
open Compression.Sheets
open Refinement Tied.Grouped
variable {S : U → Edge} (D : Ops (physicalTypes S) Q)
    (n : LabelsFor k Γ (before g t S) G) (p : lineCover g t S G)

omit [Fintype M] [Fintype U] in
theorem thin_after (S : U → Edge) (e : M ⊕ (J ⊕ J) × U)
    (a : Tied.Grouped.retained e)
    (h : ∀ s, Fintype.card (((Tied.Grouped.wires (J ⊕ J) (before g t S)) e).sectors.V s) = 1) :
    ∀ s, Fintype.card ((after g t S e).sectors.V s) = 1 := by
  cases e
  · exact a.elim
  exact h

theorem mixed_support (c : Compression.Closed G) (h : MixedCopies g t x u)
    (f : RetainedOrdinary (sourceData g t D n x)) :
    OrdinaryCuts (alignedData g t D p u) := by
  have b : RetainedOrdinary (merged g t n p (alignedData g t D p u)) := by
    rw [stack_identity g t D n p (h.rows g t c)]
    exact Tied.Grouped.ordinary _ f
  intro i j
  rcases cases_after g t S ((p.node i).edge j) with l | ⟨a,w⟩
  · exact .inr l
  rcases b i j a with r|l
  · left
    intro v
    obtain ⟨s,⟨q⟩⟩ := w v ((p.node i).sign j)
    exact Refinement.returns (N := Tied.Grouped.nodes (J ⊕ J) n.node)
      (blocks g t S) p q (r s)
  exact Or.inr (thin_after g t S _ a l)

end Holant.Layout.Network.Faces
