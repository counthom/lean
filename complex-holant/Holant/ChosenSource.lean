import Holant.ChosenReadout

/-! # The trace being computed is the original local assignment -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Compression Tower Measurement Measurement.Device
open Residual.Scaling.Words
variable {Γ : Menu} {k : Subfield ℂ} {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {v : J → J ⊕ J → ℤ}
    {M I : Type} {q : I → Port}
    (g : ∀ j, Device k Γ (q j).wire v) (z : ∀ j, (g j).B) (t : M → I)
variable {U X Y Z : Type} [Fintype M] [DecidableEq M] [Fintype U] [DecidableEq U]
    [Fintype X] [Fintype Y] [Fintype Z] {S : U → Edge} {Q : U → Port}
    {G : X → Ports (M ⊕ U)} {H : Y → Ports (M ⊕ U)}
    {N : Z → Ports (M ⊕ (J ⊕ J) × U)}
    {x : State (ports (portAt q t) Q) G}
    {y : State (ports (doubled (portAt q t)) Q) H}
    {u : State (ports (packed g t) (layers (J ⊕ J) Q)) N}
    (D : Ops (physicalTypes S) Q) (b : Sections S)
    {σ : Equiv.Perm M} (ht : ∀ i, t (σ i) = t i) {s : Finset M}
    (p : LabelsFor k Γ (edges (equalBank g t) (copies (J ⊕ J) S)) N)
    (a : Compression.Closed N)
    (m : LabelsFor k Γ (edges (otherBank g t) S) H) (c : Compression.Closed H)
open Measurement.Closing
variable (n : LabelsFor k Γ (before g t S) G) (f : Compression.Closed G)

abbrev oldBank := fun i => oldEdge (P := q (t i)) (g (t i))
abbrev sectors : Sections (oldBank g t) := fun i => z (t i)
abbrev oldChoice := label n (mixed (sameProfile (sectors g z t)) (sameProfile b))
abbrev oldValue (x : State (ports (portAt q t) Q) G) :=
  value (sourceData g t D n x) (oldChoice g z t b n)

include f in
theorem source_value (x : State (ports (portAt q t) Q) G) :
    oldValue g z t D b n x = (reduceAt g z t (selected D b x)).trace := by
  let L : Ops (physicalTypes (oldBank g t)) (portAt q t) :=
    fun i _ => (1 : Sq (q (t i)).ι)
  have e : oldOps g t D = ops L D := by funext i s; cases i <;> rfl
  rw [oldValue,sourceData,e,oldChoice,selected_value D b n f]
  have u : gates L (sectors g z t) = fun i => (g (t i)).S.into (z (t i)) 1 :=
    funext (original_gate g z t)
  rw [u]
  exact Measurement.Closing.projected (spaces (p := portAt q t) (deviceAt g t))
    (sectorAt g z t) _

end Holant.Layout.Network.Faces
