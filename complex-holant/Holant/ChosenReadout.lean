import Holant.ChosenGates

/-! # Entry formulas for a fixed choice on the retained wires -/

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

abbrev picked (l : Labels (Device.words g z t)) :=
  label p (equalProfile g z t (sameProfile b) l)

abbrev pairedChoice (l : Labels (rays g z t)) :=
  label m (mixed (sameProfile (sameRays g z t l)) (sameProfile b))

include a in
theorem support_value
    (h : copiedEntry (sections (p := portAt q t) (deviceAt g t)) x u)
    (l : Labels (Device.words g z t)) :
    value (alignedData g t D p u) (picked g z t b p l) =
      firstValue (p := portAt q t) (deviceAt g t) (sectorAt g z t)
        (selected D b x) l l := by
  refine (selected_value (copiedOps (J ⊕ J) D) (spreadSections (J ⊕ J) b)
    p a (equalOp g t) (sameWords g z t l) u).trans ?_
  rw [copied_selected D b _ h,← parallel_same g z t]
  exact congrArg (close _) (funext (word_gate g z t l))

include c in
theorem paired_value
    (h : pairedEntry (dummy (ambient q t) σ (sizes σ (Device.physical q) t ht)) x y)
    (l : Labels (rays g z t)) :
    value (oppositeData g t D m y) (pairedChoice g z t b m l) =
      matched (p := portAt q t) (deviceAt g t) (sectorAt g z t) (selected D b x) σ
        (sizes σ (Device.physical q) t ht) l l := by
  refine (selected_value D b m c (otherOp g t) (sameRays g z t l) y).trans ?_
  rw [paired_selected D b h,← independent_same g z t ht]
  exact congrArg (close _) (funext (ray_gate g z t l))

end Holant.Layout.Network.Faces
