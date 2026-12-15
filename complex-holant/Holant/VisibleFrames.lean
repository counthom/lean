import Holant.GraphOrdinary
import Holant.PathReindex

/-!
# Frames for testing strings through partially used line alphabets

A dormant sector is given an occupied frame only inside the auxiliary
path tests. The numerical contraction and its sector labels never use
this replacement. No atom of degree at least two can start on a line.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Network
open Classical Replica Residual

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k k' : Subfield ℂ} {Γ : Menu} {x y : Data R N}

variable (y) (e : E) (b : Bool) (s : (R e).sectors.I)

def alternate := ∃ t, Seen y ⟨e,t⟩ b ∧
  Fintype.card ((R e).sectors.V s) = Fintype.card ((R e).sectors.V t)

def visibleFrame :=
  if Seen y ⟨e,s⟩ b then axisFrame R e b s
  else if h : alternate y e b s then
    (axisFrame R e b h.choose).submatrix id (Fintype.equivOfCardEq h.choose_spec.2)
  else axisFrame R e b s

theorem visible_frame : Frame (visibleFrame y e b s) := by
  unfold visibleFrame
  split
  · exact (R e).sectors.frame_target s b
  split
  · exact Path.frame_reindex ((R e).sectors.frame_target _ _) _
  exact (R e).sectors.frame_target _ _

variable {y e b s}

theorem Seen.frame (h : Seen y ⟨e,s⟩ b) :
    visibleFrame y e b s = axisFrame R e b s := ite_eq_left h

theorem Regular.representative (f : Regular y) (c : Closed R N) (e : E) (b : Bool)
    (s : (R e).sectors.I) :
    ∃ (t : (R e).sectors.I) (u : (R e).sectors.V s ≃ (R e).sectors.V t),
      Seen y ⟨e,t⟩ b ∧ visibleFrame y e b s = (visibleFrame y e b t).submatrix id u := by
  by_cases h : Seen y ⟨e,s⟩ b
  · exact ⟨s,Equiv.refl _,h,rfl⟩
  have g : alternate y e b s := by
    obtain ⟨l,t,r⟩ := (f.sector c e b).resolve_left (fun u => h (u s))
    exact ⟨t,r,(l s).trans (l t).symm⟩
  refine ⟨g.choose,Fintype.equivOfCardEq g.choose_spec.2,g.choose_spec.1,?_⟩
  rw [g.choose_spec.1.frame,visibleFrame,ite_eq_right h,dite_eq_left g]

theorem Minimum.visible (h : Minimum k k' Γ R N x y) (f : Regular y) (c : Closed R N)
    (e : E) (b : Bool) : SlotControl k' (atTarget R N y) ((large R N e).side b)
      (visibleFrame y e b) := by
  rcases f.sector c e b with u|⟨u,_⟩
  · rw [show visibleFrame y e b = axisFrame R e b from funext fun s => (u s).frame]
    exact h.edges e b
  exact (h.edges e b).lines u (visible_frame _ _ _)

end Holant.Layout.Network
