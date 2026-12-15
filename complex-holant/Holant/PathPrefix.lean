import Holant.PathScreen

/-!
# The factor at a prescribed path

An impossible continuation is assigned the scalar algebra. This makes
the branching law uniform even at a vertex of arity one.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Path.System
open Classical Replica Residual

variable {k : Subfield ℂ} {Γ : Menu} {D : Type} {g : System k Γ D} {i j : D}
  {s : g.S i} {t : g.S j} {w : List D} {L : Link (g.V i s) (g.V j t)}

theorem Run.screen (h : g.Run i s w j t L) : Nonempty (g.Screen i w j) := by
  induction w using List.reverseRecOn generalizing j with
  | nil =>
    cases h
    exact ⟨Screen.nil _ _⟩
  | append_singleton w e ih =>
    obtain ⟨m,b,H,K,r,f,hL⟩ := h.cut
    obtain ⟨d⟩ := ih r
    obtain rfl := h.last
    obtain ⟨u,rfl⟩ := f.one
    exact ⟨d.step u⟩

def feasible (g : System k Γ D) (i : D) (s : g.S i) (w : List D) : Prop :=
  ∃ j t L, g.Run i s w j t L

def alg (g : System k Γ D) (i : D) (s : g.S i) (w : List D) : Actions (g.V i s) :=
  if g.feasible i s w then fun X => ∃ j t L, g.Run i s w j t L ∧ L.domain X else scalars

theorem Screen.alg_eq (d : g.Screen i w j) (s : g.S i) : g.alg i s w = d.root s := by
  obtain ⟨t,L,h⟩ := d.full s
  rw [alg,ite_eq_left (show g.feasible i s w from ⟨_,_,_,h⟩)]
  funext X
  apply propext
  constructor
  · rintro ⟨e,b,K,r,a⟩
    obtain rfl := d.unique r
    rwa [← (d.showAt r).2]
  · intro hx
    exact ⟨_,_,L,h,by rwa [(d.showAt h).2]⟩

theorem Run.alg_eq (h : g.Run i s w j t L) : g.alg i s w = L.domain := by
  obtain ⟨d⟩ := h.screen
  exact (d.alg_eq s).trans (d.showAt h).2.symm

theorem alg_nil (g : System k Γ D) (i : D) (s : g.S i) : g.alg i s [] = whole :=
  (Screen.nil g i).alg_eq s

theorem Screen.refines (d : g.Screen i w j) (s : g.S i) :
    Split (g.alg i s w) (fun u => g.alg i s (w ++ [g.toD j u])) := by
  rw [d.alg_eq]
  have e : (fun u => g.alg i s (w ++ [g.toD j u])) = fun u => d.child u s :=
    funext fun u => (d.step u).alg_eq s
  rw [e]
  exact d.fork s

theorem infeasible (h : ¬g.feasible i s w) : g.alg i s w = scalars := by
  rw [alg,ite_eq_right h]

theorem feasible.drop {e : D} (h : g.feasible i s (w ++ [e])) : g.feasible i s w := by
  obtain ⟨_,_,_,r⟩ := h
  obtain ⟨m,b,H,_,r,_⟩ := r.cut
  exact ⟨m,b,H,r⟩

theorem Screen.outside (d : g.Screen i w j) (s : g.S i) (e : D)
    (h : e ∉ Set.range (g.toD j)) : g.alg i s (w ++ [e]) = scalars := by
  apply infeasible
  rintro ⟨_,_,_,r⟩
  obtain ⟨m,b,H,K,r,f,_⟩ := r.cut
  obtain rfl := d.unique r
  exact h f.one

end Holant.Layout.Path.System
