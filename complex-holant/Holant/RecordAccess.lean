import Holant.RecordSides

/-! # Restriction to prepared sectors uses the two available oblique maps -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Compression Tower Measurement
variable {U : Type} [Fintype U] [DecidableEq U] {S : U → Edge} (b : Sections S)
variable (w : Frames b) {Q : U → Port} (D : Ops (physicalTypes S) Q)
variable {Γ : Menu} {k : Subfield ℂ}

structure Pickable (k : Subfield ℂ) (Γ : Menu) : Prop where
  wire : ∀ i, Has k Γ (w i) 1
  maps : ∀ i s, ConeMap k Γ ((w i).side s) ((Q i).wire.side s) (pickOps b w D i s)

abbrev FramesAt (S : U → Edge) := ∀ i j, Bundle ((S i).sectors.V j)

omit [Fintype U] [DecidableEq U] in
theorem pickable (f : FramesAt S) (a : ∀ i, Prepared k Γ (S i).port (S i).sectors (f i))
    (h : Usable k Γ D) : Pickable b (fun i => f i (b i)) D k Γ := by
  refine ⟨fun i => (a i).wire _,?_⟩
  intro i s
  cases s
  · exact (coneMap_of_has ((a i).put (b i))).transpose.mul (h.maps i false)
  exact (coneMap_of_has ((a i).read (b i))).mul (h.maps i true)

variable {M Y : Type} [Fintype M] [Fintype Y] {H : Y → Ports (M ⊕ U)} {A : M → Edge}
    {ls : List LineType}

omit [Fintype U] [Fintype M] [Fintype Y] [DecidableEq U] in
theorem Pickable.labels (H : Y → Ports (M ⊕ U)) (h : Pickable b w D k Γ)
    (l : ∀ i, Recorded k Γ ls (A i)) :
    Nonempty (LabelsFor k Γ (edges A (pinned b w)) H) := by
  apply choose_labels
  rintro (i|i)
  · exact (l i).shows
  exact ⟨Bundle.empty,Alphabet.empty,Exposed.constant (h.wire i)⟩

end Holant.Layout.Network.Faces
