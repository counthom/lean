import Holant.ResidualSelections

/-!
# The three transfer algebras of a partition

Choose a site outside a selected subset. The grouped tensor gives the
three ordinary marginal tests for the site, the subset, and their union.
The first-slot marginal is preserved by this regrouping.
-/

namespace Holant.Residual
open Matrix Classical
noncomputable section

variable {A J : Type} {V : J → Type} [DecidableEq J] [Fintype J] [∀ j, Fintype (V j)]
  (f : Matrix A (∀ j, V j) ℂ) {i : J} {s : Finset J} (hi : i ∉ s)

def slotCut (f : Matrix A (∀ j, V j) ℂ) {i : J} {s : Finset J} (hi : i ∉ s) :
    Matrix (A × V i × Slice V s) (Rest V (insert i s)) ℂ :=
  segmented f (coordinatesAt V hi)

def grouped (f : Matrix A (∀ j, V j) ℂ) {i : J} {s : Finset J} (hi : i ∉ s) :=
  slotCut f hi * (slotCut f hi)ᴴ

theorem grouped_partial : partialLeft (grouped f hi) = f * fᴴ :=
  partial_segmented f (coordinatesAt V hi)

variable [Fintype A] [DecidableEq A] [∀ j, DecidableEq (V j)] (X : Sq A)

theorem through_insert : Through f (insert i s) X ↔ Transfers (grouped f hi) X :=
  selections_iff f (view _) (replacePart _) (coordinatesAt V hi)
    (coordinatesAt V hi).surjective (unpack V hi)
    (fun p r => joinAt_both hi p.1 p.2 r) (fun p r => joinAt_change_both hi p.1 p.2 r) X

theorem toSlot_iff : ToSlot f i X ↔ Transfers (dropRight (grouped f hi)) X := by
  let e (z : V i × Slice V s × Rest V (insert i s)) := joinAt i s z.1 z.2.1 z.2.2
  have hs : Function.Surjective e := by
    intro z
    obtain ⟨⟨⟨a, u⟩, r⟩, hz⟩ := (coordinatesAt V hi).surjective z
    exact ⟨(a, u, r), hz⟩
  rw [grouped, dropRight_gram]
  exact selections_iff f (fun z => z i) (fun z => Function.update z i) e hs (.refl _)
    (fun a z => joinAt_self a z.1 z.2) (fun a z => joinAt_update a z.1 z.2) X

theorem through_smaller : Through f s X ↔ Transfers (dropMiddle (grouped f hi)) X := by
  let e (z : Slice V s × V i × Rest V (insert i s)) := joinAt i s z.2.1 z.1 z.2.2
  have hs : Function.Surjective e := by
    intro z
    obtain ⟨⟨⟨a, u⟩, r⟩, hz⟩ := (coordinatesAt V hi).surjective z
    exact ⟨(u, a, r), hz⟩
  rw [grouped, dropMiddle_gram]
  exact selections_iff f (view s) (replacePart s) e hs (.refl _)
    (fun u z => joinAt_part hi z.1 u z.2) (fun u z => joinAt_change hi z.1 u z.2) X

end
end Holant.Residual
