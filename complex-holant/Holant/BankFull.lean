import Holant.BankEvaluation

/-! # The entire retained port of the physical child has a return -/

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
    (w : Frames b) (m : LabelsFor k Γ (edges (otherBank g t) (pinned b w)) H) (c : Compression.Closed H)
open Measurement.Closing
variable (n : LabelsFor k Γ (before g t S) G) (f : Compression.Closed G)

theorem narrow_readout
    (h : pairedEntry (dummy (ambient q t) σ (sizes σ (Device.physical q) t ht)) x y)
    (e f : Labels (rays g z t)) (v : Bounds (uniqueProfile b w)) :
    (devicesLines g z t (uniqueProfile b w) m c).readout
      (m.expose (narrow g z t D b w y)) e f v =
      independentRaw g z t ht (transform D (sameProfile b) x v) e f := by
  rw [narrow,devicesLines,routing_entry,paired_read (pickOps b w D) (uniqueProfile b w) h,
    transform_pin]
  exact congrArg (close _) (funext (pairOp_gate g z t e f))

include a c f in
theorem narrow_full [IsAlgClosed k] [ConjField k] (hg : Γ.over k) (hq : NoQ k Γ)
    (hs : Starts σ s)
    (copied : copiedEntry (sections (p := portAt q t) (deviceAt g t)) x u)
    (paired : pairedEntry (dummy (ambient q t) σ (sizes σ (Device.physical q) t ht)) x y)
    (access : Usable k Γ D) (available : Available k Γ u)
    (cuts : OrdinaryCuts (alignedData g t D p u))
    (nz : oldValue g z t D b n x ≠ 0) :
    ∀ j : U × Bool, FullAt (m.expose (narrow g z t D b w y)) (keep j) () := by
  obtain ⟨l,h⟩ := support_witness g z t D b p a n f copied nz
  have v := robust_source g z t D b p a hg hq copied access available l cuts h
  exact Lines.survive g z t ht hs (devicesLines g z t (uniqueProfile b w) m c)
    (transform D (sameProfile b) x) (narrow_readout g z t D b ht w m c paired)
    l (Robust.pinned_copies b w v)

end Holant.Layout.Network.Faces
