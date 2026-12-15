import Holant.RecordAccess

/-! # The recorded opposite graph is an ordinary program input -/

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
variable {ps : List Port} {ls : List LineType}

omit [DecidableEq U] [DecidableEq M] in
theorem narrow_available (hg : Γ.over k)
    (a : Pickable b w D k Γ) (h : Available k Γ y) :
    Available k Γ (narrow g z t D b w y) := by
  apply h.convert
  rintro (i|i) j
  · exact (pairOp_access g z t hg).maps i j
  exact a.maps i j

abbrev narrowGraph (y : State (ports (doubled (portAt q t)) Q) H) :=
  unlabelled (R := edges (otherBank g t) (pinned b w)) c (narrow g z t D b w y)

abbrev narrowRecording (y : State (ports (doubled (portAt q t)) Q) H) :=
  Recording (R := edges (otherBank g t) (pinned b w)) k Γ c (narrow g z t D b w y)

include a c f in
theorem recorded_child [IsAlgClosed k] [ConjField k] (hg : Γ.over k) (hq : NoQ k Γ)
    (hs : Starts σ s)
    (copied : copiedEntry (sections (p := portAt q t) (deviceAt g t)) x u)
    (paired : pairedEntry (dummy (ambient q t) σ (sizes σ (Device.physical q) t ht)) x y)
    (access : Usable k Γ D) (available : Available k Γ u)
    (cuts : OrdinaryCuts (alignedData g t D p u))
    (pick : Pickable b w D k Γ) (physical : Available k Γ y)
    (types : ∀ i, Tower.port (w i) ∈ ps ∨ Tower.port (w i) ∈ ls.map LineType.port)
    (lines : ∀ i, Recorded k Γ ls (otherBank g t i))
    (nz : oldValue g z t D b n x ≠ 0) :
    ∃ B : Diagram Y, Diagram.Input k Γ ps ls B ∧
      oldValue g z t D b n x = B.scalar / dimensions (fun i => SectorAt g z (t i)) s ∧
      Diagram.Growth 2 (narrowGraph g z t D b w c y) B ∧
      narrowRecording g z t D b w c y B := by
  obtain ⟨l⟩ := pick.labels b w D H lines
  have r := narrow_full g z t D b ht p a w l c n f hg hq hs copied paired access available cuts nz
  obtain ⟨B,h,e,d⟩ := record_sides l _ c (narrow_available g z t D b w hg pick physical)
    types pick.wire lines r
  exact ⟨B,h,by rw [e]; exact narrow_value g z t D b ht w c n f hs paired,d⟩

end Holant.Layout.Network.Faces
