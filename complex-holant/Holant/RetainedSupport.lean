import Holant.RetainedMaps

/-! # The aligned measurement rules out a defect on all restricted ports -/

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

include a in
theorem robust_source [IsAlgClosed k] [ConjField k] (hg : Γ.over k) (hq : NoQ k Γ)
    (copied : copiedEntry (sections (p := portAt q t) (deviceAt g t)) x u)
    (access : Usable k Γ D) (available : Available k Γ u)
    (l : Labels (Device.words g z t))
    (cuts : OrdinaryCuts (alignedData g t D p u))
    (nz : value (alignedData g t D p u) (picked g z t b p l) ≠ 0) :
    Robust (spread (J ⊕ J) (sameProfile b))
      (fun w => parallelRaw g z t
        (fun j => transform D (sameProfile b) x (flatten _ (sameProfile b) w j)) l) := by
  have e := (usable_bank (P := packed g t) (fun i => (g (t i)).supportCarrier)).combine
    (access.lift (J ⊕ J))
  obtain ⟨v,f⟩ := (e.family p a available).minimum hg hq ⊤
  have y : (asClosed p a).Admissible v (picked g z t b p l) := by
    by_contra q
    exact nz (f.zero (asClosed p a) _ q)
  rw [← funext (aligned_readout g z t D (sameProfile b) p a copied l)]
  exact expose_robust _ _ f (f.regular cuts (fun i => ⟨_,y.2 i⟩)) y

end Holant.Layout.Network.Faces
