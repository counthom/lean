import Holant.ChosenSource

/-! # Both sums for a single prescribed assignment of the old sectors -/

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

include f a in
theorem support_sum (h : copiedEntry (sections (p := portAt q t) (deviceAt g t)) x u) :
    (∑ l, value (alignedData g t D p u) (picked g z t b p l)) =
      (oldValue g z t D b n x) ^ Fintype.card (J ⊕ J) := by
  rw [source_value g z t D b n f]
  simp_rw [support_value g z t D b p a h]
  exact first_power (p := portAt q t) (deviceAt g t) (sectorAt g z t) _

include f a in
theorem support_witness (h : copiedEntry (sections (p := portAt q t) (deviceAt g t)) x u)
    (nz : oldValue g z t D b n x ≠ 0) :
    ∃ l, value (alignedData g t D p u) (picked g z t b p l) ≠ 0 := by
  by_contra! h0
  have v := support_sum g z t D b p a n f h
  rw [Finset.sum_eq_zero (fun i _ => h0 i)] at v
  exact pow_ne_zero _ nz v.symm

include f c in
theorem opposite_sum (hs : Starts σ s)
    (h : pairedEntry (dummy (ambient q t) σ (sizes σ (Device.physical q) t ht)) x y) :
    oldValue g z t D b n x =
      (∑ l, value (oppositeData g t D m y) (pairedChoice g z t b m l)) /
        dimensions (fun i => SectorAt g z (t i)) s := by
  rw [source_value g z t D b n f]
  simp_rw [paired_value g z t D b ht m c h]
  exact Device.ordinary σ g z t ht _ hs

end Holant.Layout.Network.Faces
