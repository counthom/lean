import Holant.PathFaithful

/-!
# Pulling a projected suffix through an arbitrary local labelling
-/

open Matrix
noncomputable section
namespace Holant.Layout.Path.System
open Classical Replica Residual

variable {k : Subfield ℂ} {Γ : Menu} {D : Type} {g : System k Γ D} {i j : D}
  {s : g.S i} {t : g.S j} {w : List D} {L : Link (g.V i s) (g.V j t)}

theorem local_faithful (a : g.Local i s) (u : g.J i) : Faithful (a.link u) :=
  move_faithful a.full u (a.sites u)

theorem Run.faithful (h : g.Run i s w j t L) : Faithful L := by
  induction h with
  | nil => exact Faithful.ident
  | cons a u r ih => exact (local_faithful a u).comp ih

theorem feasible.all (h : g.feasible i s w) (t : g.S i) : g.feasible i t w := by
  obtain ⟨j,r,L,h⟩ := h
  obtain ⟨d⟩ := h.screen
  exact ⟨j,d.full t⟩

theorem feasible.uncons {e : D} (h : g.feasible i s (e::w)) :
    (∃ u, g.toD i u = e) ∧ ∀ t, g.feasible e t w := by
  obtain ⟨j,t,L,h⟩ := h
  cases h with
  | cons a u r => exact ⟨⟨u,rfl⟩,feasible.all ⟨_,_,_,r⟩⟩

theorem recurrence (a : g.Local i s) (u : g.J i) (w : List D) (X : Sq (g.V i s)) :
    g.alg i s (g.toD i u :: w) X ↔
      ∃ Y, a.link u X Y ∧ g.alg (g.toD i u) (a.mark u) w Y := by
  by_cases hv : g.feasible (g.toD i u) (a.mark u) w
  · obtain ⟨j,t,L,r⟩ := hv
    rw [(Run.cons a u r).alg_eq,r.alg_eq]
    exact ⟨fun ⟨Y,K,h,e⟩ => ⟨K,h,Y,e⟩,fun ⟨K,h,Y,e⟩ => ⟨Y,K,h,e⟩⟩
  rw [infeasible hv,infeasible (show ¬g.feasible i s (g.toD i u :: w) from
    fun h => hv (h.uncons.2 _))]
  have hf := local_faithful a u
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨_,hf.scalar c,c,rfl⟩
  rintro ⟨Y,h,e⟩
  exact (hf.scalar_iff h).mpr e

theorem recur_action (a : g.Local i s) (u : g.J i) (w : List D) {X Y} (h : a.link u X Y) :
    g.alg i s (g.toD i u :: w) X ↔ g.alg (g.toD i u) (a.mark u) w Y := by
  rw [recurrence a]
  exact ⟨fun ⟨Z,hz,he⟩ => (local_faithful a u).right hz h ▸ he,fun e => ⟨_,h,e⟩⟩

end Holant.Layout.Path.System
