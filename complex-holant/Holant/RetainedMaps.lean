import Holant.RetainedProfile

/-! # Both evaluations agree on the restricted boundary -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Compression Tower Measurement
variable {U : Type} [Fintype U] [DecidableEq U] {S : U → Edge} (b : Sections S)
variable (w : Frames b) {Q : U → Port} (D : Ops (physicalTypes S) Q)

theorem Robust.pinned_copies {K : Type} [Fintype K] [DecidableEq K]
    {v : Bounds (spread K (sameProfile b)) → ℂ}
    (h : Robust (spread K (sameProfile b)) v) : Robust (spread K (uniqueProfile b w)) v :=
  Robust.pin (S := copies K S) (spreadSections K b) (fun i => w i.2) h

abbrev pickOps : Ops (physicalTypes (pinned b w)) Q :=
  fun i s => sectorRead (S i).sectors (b i) s * D i s

omit [Fintype U] [DecidableEq U] in
theorem part_pin : part (uniqueProfile b w) (pickOps b w D) = part (sameProfile b) D := by
  funext i
  have e : sectorRead (pinned b w i.1).sectors () i.2 = 1 := by
    cases i with | mk i s => cases s <;> simp [sectorRead,pinned,Compression.edges,oneSector]
  change sectorRead (pinned b w i.1).sectors () i.2 * (pickOps b w D i.1 i.2) = _
  rw [e,Matrix.one_mul]

abbrev uniqueSections : Sections (pinned b w) := fun _ => ()

omit [Fintype U] [DecidableEq U] in
theorem gates_pin : gates (pickOps b w D) (uniqueSections b w) = gates D b := by
  funext i
  change (((S i).sectors.c.E (b i))ᵀ * D i false)ᵀ * 1 *
    ((S i).sectors.c.R (b i) * D i true) = _
  rw [Matrix.mul_one,transpose_mul,transpose_transpose,Matrix.mul_assoc,← Matrix.mul_assoc ((S i).sectors.c.E (b i)),
    (S i).sectors.laws.proj,← Matrix.mul_assoc]
  rfl

variable {M X : Type} [Fintype M] [Fintype X] {P : M → Port}
    {G : X → Ports (M ⊕ U)} (x : State (ports P Q) G)

theorem transform_pin :
    transform (pickOps b w D) (uniqueProfile b w) x = transform D (sameProfile b) x := by
  unfold transform
  rw [part_pin]

theorem selected_pin :
    selected (pickOps b w D) (uniqueSections b w) x = selected D b x := by
  unfold selected weight
  rw [gates_pin]

end Holant.Layout.Network.Faces
