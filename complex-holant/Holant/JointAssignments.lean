import Holant.SectionTotal

/-! # Indexing the joint measurement by the type and the selected local sector -/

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
    (n : LabelsFor k Γ (before g t S) G) (p : lineCover g t S G)
open Measurement.Closing
variable (c : Compression.Closed G)

abbrev Sorts := Σ i, (g i).B
abbrev physicalAt (i : Sorts g) := q i.1
abbrev assigned (i : Sorts g) : Device k Γ (physicalAt g i).wire v := g i.1
abbrev chosen (i : Sorts g) : (assigned g i).B := i.2
abbrev Choices := Sections (oldBank g t)
abbrev groupedAt (a : Choices g t) (i : M) : Sorts g := ⟨t i,a i⟩
variable (a : Choices g t) (b : Sections S)

abbrev pieceValue (x : State (oldInput q t (physicalTypes S)) G) :=
  value (original g t n x) (label n (mixed (sameProfile a) (sameProfile b)))

include c in
theorem pieces_total (x : State (oldInput q t (physicalTypes S)) G) :
    (∑ a : Choices g t, ∑ b : Sections S, pieceValue g t n a b x) = closedValue x := by
  refine (sections_sum (A := oldBank g t) (S := S) n c (oldOps g t (identityOps S)) x).trans ?_
  exact congrArg (fun z : Σ w : M ⊕ U → Port, State w G => closedValue z.2)
    (original_id g t x)

abbrev readings := Labels (Device.words (q := physicalAt g) (assigned g) (chosen g) (groupedAt g t a))
abbrev powerChoice (l : readings g t a) :=
  picked (q := physicalAt g) (assigned g) (chosen g) (groupedAt g t a) b p l
abbrev testValue (u : State (newInput g t (physicalTypes S)) (Sheets.portList (J ⊕ J) G))
    (l : readings g t a) :=
  value (alignedData g t (identityOps S) p u) (powerChoice g t p a b l)

include c in
theorem pieces_power (e : MixedCopies g t x u) :
    (∑ l, testValue g t p a b u l) = (pieceValue g t n a b x) ^ Fintype.card (J ⊕ J) :=
  support_sum (q := physicalAt g) (assigned g) (chosen g) (groupedAt g t a) (identityOps S) b p
    (Sheets.closed _ c) n c (e.entry g t)

end Holant.Layout.Network.Faces
