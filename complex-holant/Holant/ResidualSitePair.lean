import Holant.ResidualSite

/-!
# Comparing moves in words with the same endpoint sectors

The exact relation between the two transported matrices is read off the
joint marginal. Consequently its ray fixes the relation, even when the
remaining tensor factors change dimensions between the two words.
-/

namespace Holant.Residual
open Matrix Classical Function
open scoped Kronecker
noncomputable section

variable {A B I : Type} {V : I → Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def jointMove (H : Sq (A × B)) (X : Sq A) (Y : Sq B) : Prop :=
  (X ⊗ₖ 1) * H = (1 ⊗ₖ Y) * H

theorem jointMove_of_scalar {H N : Sq (A × B)} {c : ℂ} (hc : N = c • H)
    {X : Sq A} {Y : Sq B} (h : jointMove H X Y) : jointMove N X Y := by
  rw [jointMove, hc, Matrix.mul_smul, Matrix.mul_smul, show (X ⊗ₖ 1) * H = _ from h]

variable [Fintype I] [DecidableEq I] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

theorem jointMove_siteState (f : Matrix A (∀ i, V i) ℂ) (i : I) (X : Sq A) (Y : Sq (V i)) :
    jointMove (siteState f i) X Y ↔
      ∀ a z, (X * f) a z = ∑ u, Y (z i) u * f a (update z i u) := by
  let hi := Finset.notMem_empty i
  let L := cutRight (slotCut f hi)
  have he (a : A) (b : V i) (u : Slice V ∅) (r : Rest V (insert i ∅)) :
      ((X ⊗ₖ (1 : Sq (V i))) * L) (a, b) (u, r) = (X * f) a (joinAt i ∅ b u r) := by
    rw [Matrix.mul_apply]
    simp [L, cutRight, slotCut, segmented, coordinatesAt, mul_apply, Fintype.sum_prod_type, one_apply]
    rfl
  have hh (a : A) (b : V i) (u : Slice V ∅) (r : Rest V (insert i ∅)) :
      (((1 : Sq A) ⊗ₖ Y) * L) (a, b) (u, r) =
        ∑ t, Y (joinAt i ∅ b u r i) t * f a (update (joinAt i ∅ b u r) i t) := by
    rw [Matrix.mul_apply]
    simp [L, cutRight, slotCut, segmented, coordinatesAt, Fintype.sum_prod_type,
      one_apply, joinAt_self, joinAt_update]
    rfl
  rw [jointMove, siteState, grouped, dropRight_gram]
  constructor
  · intro hm a z
    obtain ⟨⟨⟨b, u⟩, r⟩, hz⟩ := (coordinatesAt V hi).surjective z
    change joinAt i ∅ b u r = z at hz
    rw [← hz, ← he, ← hh]
    exact congrArg (fun M => M (a, b) (u, r)) (gram_drop hm)
  · intro hm
    have hg : (X ⊗ₖ (1 : Sq (V i))) * L = ((1 : Sq A) ⊗ₖ Y) * L := by
      ext ⟨a, b⟩ ⟨u, r⟩
      rw [he, hh, hm]
    change (X ⊗ₖ (1 : Sq (V i))) * (L * Lᴴ) = ((1 : Sq A) ⊗ₖ Y) * (L * Lᴴ)
    rw [← Matrix.mul_assoc, hg, Matrix.mul_assoc]

def linkState (v : (∀ i, V i) → ℂ) (i : I) (j : Neighbour i) := siteState (rowAt v i) j

theorem moves_iff_joint (v : (∀ i, V i) → ℂ) (i : I) (j : Neighbour i)
    (X : Sq (V i)) (Y : Sq (V j.val)) :
    Moves v i j.val X Y ↔ jointMove (linkState v i j) X Y :=
  (move_at_iff v i j X Y).trans (jointMove_siteState (rowAt v i) j X Y).symm

end
end Holant.Residual
