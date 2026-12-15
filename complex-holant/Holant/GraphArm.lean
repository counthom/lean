import Holant.VisibleFrames

/-!
# Reading a vertex from one specified incoming incidence
-/

open Matrix
noncomputable section
namespace Holant.Layout
open Classical Replica Residual

theorem Packing.member {I : Type} [Fintype I] [DecidableEq I] {W : I → Type}
    {w : ∀ i, Bundle (W i)} (p : Packing w) {Γ : Menu} (h : Live Γ p.slots)
    (i : I) : Live Γ (w i) := by
  apply (live_ports _).mpr
  intro z hz
  apply (live_ports _).mp h
  rw [p.ports,sum_others _ i]
  exact Multiset.mem_add.mpr (.inl hz)

namespace Network
variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k k' : Subfield ℂ} {Γ : Menu} {x y : Data R N}

abbrev rev (d : E × Bool) : E × Bool := (d.1,!d.2)

omit [Fintype E] in
theorem rev_rev : Function.Involutive (rev (E := E)) := by rintro ⟨e,b⟩; simp [rev]

omit [Fintype E] in
theorem rev_ne (d : E × Bool) : rev d ≠ d := by cases d; simp [rev]

abbrev point (R : E → Edge) (N : X → Node R) (y : Data R N) (d : E × Bool) : Path.Point where
  A := (R d.1).port.ι
  w := (large R N d.1).side d.2
  S := (R d.1).sectors.I
  V := (R d.1).sectors.V
  E := visibleFrame y d.1 d.2
  frame t := visible_frame y d.1 d.2 t

theorem live_edge (y : Data R N) (i : X) (j : (N i).I) :
    Live (atTarget R N y) (boundary R N i j) := by
  apply (panel R N i).member _ j
  let T := vertices R N
  have he : labelled (T i).label (T i).actual (Vertex.packed T y i) ∈ Vertex.system T y :=
    List.mem_append_left _ (mem_listed.mpr ⟨i,rfl⟩)
  exact (live_draw (k := ⊤) (.named he)).left

theorem Closed.wire (c : Closed R N) (y : Data R N) (d : E × Bool) :
    Has k (atTarget R N y) (point R N y d).w 1 := by
  obtain ⟨⟨i,j⟩,rfl⟩ := c.surjective d
  exact (live_edge y i j).identity

variable (R N) (i : X) (j : (N i).I)

abbrev toward := address R N ⟨i,j⟩
abbrev away (l : Neighbour j) := rev (toward R N i l.val)

theorem direction (y : Data R N) (l : Neighbour j) :
    (point R N y (away R N i j l)).w.dual = boundary R N i l.val := by
  change ((large R N ((N i).edge l.val)).side (!(N i).sign l.val)).dual = _
  cases he : (N i).sign l.val <;> simp [boundary,he]

theorem present (t : Active y i) : Seen y (visit N i t.val j) ((N i).sign j) :=
  ⟨i,t,j,rfl,rfl⟩

theorem outward (h : Minimum k k' Γ R N x y) (l : Neighbour j) (t : Active y i) :
    (point R N y (away R N i j l)).out ((N i).sector t.val l.val) =
      target R N i t.val l.val := by
  let u := (N i).sector t.val l.val
  change bar (visibleFrame y ((N i).edge l.val) (!(N i).sign l.val) u) = _
  rw [(h.opposite (present R N i l.val t)).frame]
  cases he : (N i).sign l.val <;> simp [target,frameAt,axisFrame,Sectors.target,he,u]

abbrev arm (k : Subfield ℂ) (y : Data R N) :
    Path.Branch k (atTarget R N y) (point R N y (toward R N i j))
      (fun l : Neighbour j => point R N y (away R N i j l)) where
  T := (N i).label.ι
  t := alphabet R N i
  labels := Vertex.labels y i
  f t := rowAt (full R N y i t) j
  rows := by
    have e : (fun l : Neighbour j => (point R N y (away R N i j l)).w.dual) =
        (fun l : Neighbour j => boundary R N i l.val) := funext (direction R N i j y)
    rw [e]
    exact (joint y i).rows j

end Network
end Holant.Layout
