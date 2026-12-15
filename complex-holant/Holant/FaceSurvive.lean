import Holant.FaceUsable

/-!
# An open product proof for the opposite network

The only hypotheses about the copied and paired states are identities of
raw vertex products. There is no separate intertwining or limit hypothesis
on either state.
-/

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

include a c in
theorem physical_nonzero [IsAlgClosed k] [ConjField k] (hg : Γ.over k) (hq : NoQ k Γ)
    (hs : Starts σ s)
    (copied : copiedEntry (sections (p := portAt q t) (deviceAt g t)) x u)
    (paired : pairedEntry (dummy (ambient q t) σ (sizes σ (Device.physical q) t ht)) x y)
    (access : Usable k Γ D) (available : Available k Γ u)
    (l : Labels (Device.words g z t))
    (cuts : OrdinaryCuts (alignedData g t D p u))
    (nz : value (alignedData g t D p u) (label p (equalProfile g z t r l)) ≠ 0) :
    ∀ j : U × Bool, FullAt (oppositeData g t D m y) (keep j) (r j) := by
  have e := (usable_bank (P := packed g t) (fun i => (g (t i)).supportCarrier)).combine
    (access.lift (J ⊕ J))
  exact opposite_nonzero g z t ht hg hq hs (devicesLines g z t r m c)
    (transform D r x) (opposite_readout g z t D r ht m c paired)
    l (equalThin g t) (label_fit p (equalProfile g z t r l))
    (aligned_readout g z t D r p a copied l) (e.family p a available) cuts nz

end Holant.Layout.Network.Faces
