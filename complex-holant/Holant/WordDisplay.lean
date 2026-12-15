import Holant.RowLinks
import Holant.ResidualSectorWords

/-!
# A single displayed tensor with a finite alphabet of words

One physical slot may have different sector dimensions at different
words. Values outside the specified active alphabet are left unrestricted.
-/

open Matrix
noncomputable section
namespace Holant.Residual.SectorWords
open Classical Replica Layout

variable {I X : Type} [Fintype I] [DecidableEq I] {k : Subfield ℂ} {Γ : Menu}

structure Display (k : Subfield ℂ) (Γ : Menu) (F : SectorWords I X) where
  W : I → Type
  [wf : ∀ i, Fintype (W i)]
  [wd : ∀ i, DecidableEq (W i)]
  w : ∀ i, Bundle (W i)
  E : ∀ i r, Matrix (W i) (F.V i r) ℂ
  ctrl : ∀ i, SlotControl k Γ (w i) (E i)
  Z : Type
  [zf : Fintype Z]
  [zd : DecidableEq Z]
  z : Bundle Z
  labels : Alphabet k Γ z
  v : Z → (∀ i, W i) → ℂ
  joint : Layout.Joint k Γ z w v
  word : X → Z
  entry : ∀ x, v (word x) = across (fun i => E i (F.mark x i)) *ᵥ F.value x

attribute [instance] Display.wf Display.wd Display.zf Display.zd

variable {F : SectorWords I X}

def Supported [Fintype X] (F : SectorWords I X) : Prop :=
  ∀ i r, IsUnit (∑ x : F.At i r, F.rows i r x * (F.rows i r x)ᴴ)

omit [Fintype I] in
theorem rows_active (i : I) (r : F.S i) (x : F.At i r) : F.rows i r x ≠ 0 := by
  rcases x with ⟨x,rfl⟩
  exact rowAt_ne (F.active x) i

theorem Supported.exists_at [Fintype X] (h : F.Supported) (i : I) (r : F.S i) :
    Nonempty (F.At i r) := by
  by_contra! h0
  have he := (h i r).ne_zero
  exact he (Fintype.sum_empty _)

namespace Display
variable (d : Display k Γ F)

def physical (i : I) (t : d.Z) := rowAt (d.v t) i
def neighbours (i : I) (x : X) (j : Neighbour i) := d.E j.val (F.mark x j.val)

theorem frame (i : I) (x : X) (j : Neighbour i) : Frame (d.neighbours i x j) :=
  (d.ctrl j.val).frame _

theorem row_eq (i : I) (r : F.S i) (x : F.At i r) :
    d.physical i (d.word x.val) = d.E i r * F.rows i r x * (across (d.neighbours i x.val))ᵀ := by
  rcases x with ⟨x,rfl⟩
  unfold physical
  rw [d.entry,row_frame]
  rfl

def grams (i : I) := firstTests (d.E i) (d.physical i)

theorem member (i : I) (r : F.S i) (x : F.At i r) :
    F.rows i r x * (F.rows i r x)ᴴ ∈ Set.range (d.grams i r) :=
  ⟨d.word x.val,first_at ((d.ctrl i).frame r) (d.frame i x.val) (d.row_eq i r x)⟩

variable [Fintype X] (h : F.Supported)

include h in
theorem trace (i : I) (r : F.S i) : ReversedTrace (d.grams i r) := by
  refine (d.joint.rows i).test d.labels (d.ctrl i) ?_ r
  intro s
  exact jointRanges_of_unit_span
    (Submodule.sum_mem _ (fun x _ => Submodule.subset_span (d.member i s x))) (h i s)

include d h in
theorem unit (i : I) (r : F.S i) (x : F.At i r) :
    IsUnit (F.rows i r x * (F.rows i r x)ᴴ) :=
  individual_full (d.trace h i r) (d.member i r) (rows_active i r) (h i r) x

include h in
theorem full (i : I) :
    Full k Γ d.z (d.w i) (fun j : Neighbour i => d.w j.val) (d.E i) (d.physical i) := by
  refine ⟨d.joint.rows i,d.labels,d.ctrl i,fun r => ?_⟩
  obtain ⟨x⟩ := h.exists_at i r
  exact ⟨d.word x.val,Others (F.Local x.val) i,inferInstance,d.neighbours i x.val,F.rows i r x,
    d.frame i x.val,d.row_eq i r x,d.unit h i r x⟩

end Display
end Holant.Residual.SectorWords
