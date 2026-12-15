import Holant.GraphArm

/-!
# Every active word is a branch entry

Its transport is precisely equality of the two slot actions on the word.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Network
open Classical Replica Residual

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k k' : Subfield ℂ} {Γ : Menu} {x y : Data R N}

variable (h : Minimum k k' Γ R N x y) (f : Regular y)

def Minimum.enter (i : X) (j : (N i).I) (t : Active y i) :
    (arm R N i j k' y).Entry ((N i).sector t.val j) where
  label := t.val
  mark l := (N i).sector t.val l.val
  R := (rowAt (row R N y i t.val) j)ᵀ
  full := ColumnFull.of_marginal (L := (rowAt (row R N y i t.val) j)ᵀ)
    (by rw [transpose_transpose]; exact (f i).full (h.display i) t j)
  sites l := Path.full_at (row R N y i t.val) j l ((f i).full (h.display i) t l.val)
  eq := by
    change rowAt (across (target R N i t.val) *ᵥ row R N y i t.val) j = _
    erw [row_frame,transpose_transpose]
    have he : (fun l : Neighbour j => (point R N y (away R N i j l)).out ((N i).sector t.val l.val)) =
        (fun l : Neighbour j => target R N i t.val l.val) :=
      funext fun l => outward R N i j h l t
    have g : (point R N y (toward R N i j)).E ((N i).sector t.val j) = target R N i t.val j :=
      (present R N i j t).frame
    erw [he,g]
    rfl

include h f

theorem Minimum.coverage (c : Closed R N) (i : X) (j : (N i).I) : (arm R N i j k' y).Covers := by
  intro s
  obtain ⟨r,u,g,e⟩ := f.representative c ((N i).edge j) ((N i).sign j) s
  obtain ⟨⟨t,ht⟩⟩ := (c.seen i j r).mp g
  subst r
  exact ⟨(h.enter f i j t).reindex u e⟩

theorem Minimum.transfer (i : X) (j : (N i).I) (t : Active y i) (l : Neighbour j) (A B) :
    (h.enter f i j t).link l A B ↔ Moves (row R N y i t.val) j l.val A Bᵀ :=
  Path.move_at (row R N y i t.val) j l A B

omit h f [Fintype E] [Fintype X] in
theorem Closed.next_distinct (c : Closed R N) (i : X) (j : (N i).I) :
    Function.Injective (away R N i j) := by
  intro u v e
  have ht := c.injective (rev_rev.injective e)
  exact Subtype.ext (eq_of_heq (Sigma.mk.inj ht).2)

omit h f [Fintype E] [Fintype X] in
theorem Closed.no_back (c : Closed R N) (i : X) (j : (N i).I) (l : Neighbour j) :
    away R N i j l ≠ rev (toward R N i j) := by
  intro e
  have ht := c.injective (rev_rev.injective e)
  exact l.property (eq_of_heq (Sigma.mk.inj ht).2)

end Holant.Layout.Network
