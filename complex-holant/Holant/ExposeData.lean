import Holant.PackedProjectors

/-! # Constructing the local words for an arbitrary system of exposed cuts -/

open Matrix
noncomputable section
namespace Holant.Layout.Network
open Classical Replica Residual Compression Measurement

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {G : X → Ports E}
    {k : Subfield ℂ} {Γ Δ : Menu} {x : State (physicalTypes R) G}

abbrev labelsAt (l : ∀ e, Bundle (R e).sectors.I) (G : X → Ports E) (i : X) (j : (G i).I) :=
  l ((G i).edge j)

structure LabelsFor (k : Subfield ℂ) (Γ : Menu) (R : E → Edge) (G : X → Ports E) where
  l : ∀ e, Bundle (R e).sectors.I
  shows : ∀ e, Exposed k Γ (l e) (R e).port.wire (R e).sectors.P
  p : ∀ i, Packing (labelsAt (R := R) l G i)
  alphabet : ∀ i, Alphabet k Γ (p i).slots

omit [Fintype E] [Fintype X] in
theorem choose_labels (G : X → Ports E)
    (h : ∀ e, Tower.Shown k Γ (R e).port.wire (R e).sectors.P) :
    Nonempty (LabelsFor k Γ R G) := by
  choose l a r using h
  choose p b using fun i => label_packing _ _ (labelsAt (R := R) l G i) (fun j => a _)
  exact ⟨l,r,p,b⟩

namespace LabelsFor

variable (d : LabelsFor k Γ R G)

abbrev node (i : X) : Node R where
  label := Tower.port (d.p i).slots
  I := (G i).I
  edge := (G i).edge
  sign := (G i).sign
  sector t := (d.p i).place.symm t

def readAt (i : X) (t : (d.node i).label.ι) (j : (G i).I) :
    Matrix (letter R d.node i t j) (endpoint R d.node i j) ℂ :=
  sectorRead (R ((G i).edge j)).sectors ((d.node i).sector t j) ((G i).sign j)

def expose (x : State (physicalTypes R) G) : Data R d.node :=
  fun z => (across (d.readAt z.1 z.2) *ᵥ tensor x z.1) ∘ (piece R d.node z.1 z.2).place.symm

def mask (R : E → Edge) (G : X → Ports E) (i : X) (j : (G i).I) :=
  sectorMask (R ((G i).edge j)).sectors ((G i).sign j)

theorem exposed_row (x : State (physicalTypes R) G) (i : X) (t : (d.node i).label.ι) :
    row R d.node (d.expose x) i t = across (d.readAt i t) *ᵥ tensor x i := by
  funext a
  exact congrArg (across (d.readAt i t) *ᵥ tensor x i) ((piece R d.node i t).place.symm_apply_apply a)

theorem original_eq (x : State (physicalTypes R) G) (i : X) (t : (d.node i).label.ι) :
    original R d.node (d.expose x) i t =
      across (fun j => mask R G i j ((d.node i).sector t j)) *ᵥ tensor x i := by
  rw [original,exposed_row,mulVec_mulVec,across_mul]
  have e : (fun j => source R d.node i t j * d.readAt i t j) =
      fun j => mask R G i j ((d.node i).sector t j) := by
    funext j
    exact sector_retract (R ((G i).edge j)).sectors _ _
  rw [e]

theorem joint_exposed (h : Available k Γ x) (i : X) :
    Joint k Γ (d.node i).label.wire (physical R d.node i) (original R d.node (d.expose x) i) := by
  rw [funext (d.original_eq x i)]
  exact joint_application (A := mask R G i) (d := incidence (physicalTypes R) G i)
    (z := labelsAt (R := R) d.l G i) (u := incidence (physicalTypes R) G i)
    (fun j => mask_slices _ (d.shows ((G i).edge j)) ((G i).sign j)) (h.in_pack i) (d.p i)

end LabelsFor
end Holant.Layout.Network
