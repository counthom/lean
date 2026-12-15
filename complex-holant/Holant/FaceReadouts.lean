import Holant.FaceDevices

/-! # The two open products are entries of the two physical measurements -/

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
    (D : Ops (physicalTypes S) Q) (r : Profile S)
    {σ : Equiv.Perm M} (ht : ∀ i, t (σ i) = t i) {s : Finset M}
    (p : LabelsFor k Γ (edges (equalBank g t) (copies (J ⊕ J) S)) N)
    (a : Compression.Closed N)
    (m : LabelsFor k Γ (edges (otherBank g t) S) H) (c : Compression.Closed H)
open Measurement.Closing

abbrev alignedData (u : State (ports (packed g t) (layers (J ⊕ J) Q)) N) :=
  p.expose (push (ops (equalOp g t) (copiedOps (J ⊕ J) D)) u)

abbrev oppositeData (y : State (ports (doubled (portAt q t)) Q) H) :=
  m.expose (push (ops (otherOp g t) D) y)

abbrev equalProfile (l : Labels (Device.words g z t)) :=
  mixed (sameEnds g z t l) (spread (J ⊕ J) r)

abbrev devicesLines := routing m c (otherThin g t) r (otherName g z t)

theorem aligned_readout
    (h : copiedEntry (sections (p := portAt q t) (deviceAt g t)) x u)
    (l : Labels (Device.words g z t)) (w : Bounds (spread (J ⊕ J) r)) :
    expose (equalThin g t) (asClosed p a) (label_fit p (equalProfile g z t r l))
      (alignedData g t D p u) w =
      parallelRaw g z t (fun j => transform D r x (flatten _ r w j)) l := by
  rw [alignedData,exposed_entry p a,copied_read D r _ h]
  exact congrArg (close _) (funext (same_gate g z t l))

theorem opposite_readout
    (h : pairedEntry (dummy (ambient q t) σ (sizes σ (Device.physical q) t ht)) x y)
    (b f : Labels (rays g z t)) (w : Bounds r) :
    (devicesLines g z t r m c).readout (oppositeData g t D m y) b f w =
      independentRaw g z t ht (transform D r x w) b f := by
  rw [devicesLines,oppositeData,routing_entry,paired_read D r h]
  exact congrArg (close _) (funext (other_gate g z t b f))

end Holant.Layout.Network.Faces
