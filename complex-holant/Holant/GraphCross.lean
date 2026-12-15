import Holant.GraphTravel

/-!
# Intersections at a moving centre

Shifting the centre embeds exactly the same algebra at the new centre.
No new test of a whole joined tree is needed.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Analysis
open Classical Replica Residual Holant.Layout.Path

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k : Subfield ℂ} {y : Data R N} (a : Analysis k R N y)
    (x : Root R) (u v : List (E × Bool))

def cross : Actions (Space x) := fun A => a.future x u A ∧ a.past x v A

theorem cross_nil : a.cross x [] v = a.past x v := by
  funext A
  have he : a.future x [] = whole := a.paths.alg_nil x.1 x.2
  simp only [cross,he,whole,true_and]

theorem nil_cross : a.cross x u [] = a.future x u := by
  funext A
  have he : a.future (back x) [] = whole := a.paths.alg_nil _ _
  simp only [cross,past,dual,he,whole,and_true]

theorem cross_flip : a.cross (back x) v u = dual (a.cross x u v) := by
  funext A
  exact propext ⟨fun ⟨h,e⟩ => ⟨(a.past_back _ _ _).mp e,h⟩,
    fun ⟨h,e⟩ => ⟨e,(a.past_back _ _ _).mpr h⟩⟩

theorem front_simple : Simple (a.future x u) := a.paths.simple _ _ _

theorem past_simple : Simple (a.past x u) := (a.front_simple (back x) u).dualize.1

theorem closed_cross (A) (h : a.cross x u v A) : a.cross x u v Aᴴ :=
  ⟨(a.front_simple x u).closed h.1,(a.past_simple x v).closed h.2⟩

theorem cross_dead (h : ¬ a.Viable x u) : a.cross x u v = scalars := by
  funext A
  apply propext
  constructor
  · intro hm
    by_cases g : Fintype.card (Space x) = 1
    · exact line_scalar g A
    have e : a.future x u = scalars := Path.System.infeasible (fun f => h ⟨f,g⟩)
    exact e ▸ hm.1
  rintro ⟨z,rfl⟩
  exact ⟨(a.front_simple x u).scalar z,(a.past_simple x v).scalar z⟩

variable {a x} {z : Root R} {L : Link (Space x) (Space z)}

theorem Pass.shift (h : a.Pass x z L) :
    Isom L (a.cross x (z.1 :: u) v) (a.cross z u (rev x.1 :: v)) where
  faithful := h.faithful
  forward := by
    rintro A ⟨hu,hv⟩
    obtain ⟨B,hb,f⟩ := (h.next _ _).mp hu
    exact ⟨B,hb,f,(h.prev _ _).mpr ⟨A,hb,hv⟩⟩
  backward := by
    rintro B ⟨hu,hv⟩
    obtain ⟨A,ha,f⟩ := (h.prev _ _).mp hv
    exact ⟨A,ha,(h.next _ _).mpr ⟨B,ha,hu⟩,f⟩

theorem cross_simple (a : Analysis k R N y) (x : Root R) (u v : List (E × Bool)) :
    Simple (a.cross x u v) := by
  induction u generalizing x v with
  | nil => rw [cross_nil]; exact a.past_simple _ _
  | cons e u ih =>
    by_cases h : a.Viable x (e::u)
    · obtain ⟨z,L,rfl,hz⟩ := a.outgoing x h
      exact ((hz.shift u v).pull (ih _ _) (a.closed_cross _ _ _)).1
    rw [a.cross_dead x _ v h]
    exact simple_scalars

theorem Pass.degree (h : a.Pass x z L) :
    degree (a.cross x (z.1 :: u) v) = degree (a.cross z u (rev x.1 :: v)) :=
  ((h.shift u v).pull (a.cross_simple _ _ _) (a.closed_cross _ _ _)).2

end Holant.Layout.Network.Analysis
