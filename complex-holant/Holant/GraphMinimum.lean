import Holant.GraphSource

/-!
# A common numerical target on all the edges of a residual network
-/

noncomputable section
namespace Holant.Layout.Network
open Classical Replica Tower

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k k' : Subfield ℂ} {Γ : Menu} {x y : Data R N}

abbrev atTarget (R : E → Edge) (N : X → Node R) (y : Data R N) :=
  Vertex.system (vertices R N) y

def axisFrame (R : E → Edge) (e : E) (b : Bool) :=
  fun i => (R e).sectors.target i b

theorem joint (y : Data R N) (i : X) :
    Joint k' (atTarget R N y) (alphabet R N i) (boundary R N i) (full R N y i) := by
  refine ⟨panel R N i,(Vertex.slices (P := vertices R N) y i).same ?_⟩
  intro t u
  exact congrFun (packed_eq R N y i t) u

structure Minimum (k k' : Subfield ℂ) (Γ : Menu) (R : E → Edge) (N : X → Node R)
    (x y : Data R N) : Prop where
  orbit : InOrbit (Vertex.wire (vertices R N)) x y
  balanced : BalancedList (Vertex.tables (vertices R N) y)
  stable : StableCones k' (atTarget R N y)
  transport : ∃ p, Vertex.Target k k' Γ p (vertices R N) (FitsEdges R N) x y
  edges : ∀ e b, SlotControl k' (atTarget R N y) ((large R N e).side b) (axisFrame R e b)

theorem Minimum.slot (h : Minimum k k' Γ R N x y) (i : X) (j : (N i).I) :
    SlotControl k' (atTarget R N y) (boundary R N i j) (frameAt R N i j) :=
  h.edges _ _

variable [IsAlgClosed k] [ConjField k]

theorem Family.minimum (h : Family k Γ R N x) (hg : Γ.over k) (hq : NoQ k Γ)
    (k' : Subfield ℂ) : ∃ y, Minimum k k' Γ R N x y := by
  obtain ⟨p,l,m⟩ := tag_map R N
  obtain ⟨y,u⟩ := (h.source l m).minimum (fits R N) (reads R N) (tagged R N h.distinct) k'
  refine ⟨y,u.orbit,u.balanced,u.stable,⟨p,u⟩,fun e b => ?_⟩
  have t := u.limit.weaken (T' := AlignedCuts (large R N e) (R e).sectors.c (R e).sectors.E)
    (fun _ z => z e)
  have st : StableCones k' (changed (atTarget R N y) (initial (atTarget R N y))) := by
    rw [changed_initial]
    exact u.stable
  obtain ⟨q,d⟩ := (h.residual e).tests (Extends.start hg)
  rw [← l e] at q d
  cases b
  · have c := t.dual_slot hq hg q d (R e).sectors.laws st (R e).sectors.frame
    rw [changed_initial] at c
    exact c
  have c := t.slot hq hg q d (R e).sectors.laws st (R e).sectors.frame
  rw [changed_initial] at c
  exact c

end Holant.Layout.Network
