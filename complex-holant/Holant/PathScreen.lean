import Holant.PathSystem

/-!
# One physical family for every choice along a projected path

The common domain is a consequence of the two comparison tests at the
start of the path. Relative changes of sector on the way are unrestricted.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Path.System
open Classical Replica Residual

section
variable {k : Subfield ℂ} {Γ : Menu} {D : Type} {g : System k Γ D} {i j : D}
  {s : g.S i} {t : g.S j} {w : List D} {L : Link (g.V i s) (g.V j t)}

theorem Run.one {e : D} (h : g.Run i s [e] j t L) :
    ∃ u : g.J i, g.toD i u = e := by
  cases h with
  | cons a u => exact ⟨u,rfl⟩

theorem Run.single (u : g.J i)
    (P : ∀ t : g.S (g.toD i u), Link (g.V i s) (g.V (g.toD i u) t) → Prop)
    (h : ∀ a : g.Local i s, P (a.mark u) (a.link u))
    {b : g.S (g.toD i u)} {K : Link (g.V i s) (g.V (g.toD i u) b)}
    (r : g.Run i s [g.toD i u] (g.toD i u) b K) : P b K := by
  suffices hh : ∀ (v : D) (e : v = g.toD i u) (c : g.S v)
      (M : Link (g.V i s) (g.V v c)), g.Run i s [v] v c M →
        (e ▸ (fun d N => P d N) : ∀ d : g.S v, Link (g.V i s) (g.V v d) → Prop) c M from
    hh _ rfl b K r
  intro v e c M f
  cases f with
  | cons a w f =>
    have eq := g.inj i e
    subst w
    cases f
    rw [Link.comp_id]
    exact h a

end

variable {k : Subfield ℂ} {Γ : Menu} {D : Type} {g : System k Γ D} {i j : D} {w : List D}

structure Screen (g : System k Γ D) (i : D) (w : List D) (j : D) where
  line : Line k Γ (g.pt i) (g.pt j)
  root : ∀ s, Actions (g.V i s)
  full : ∀ s, ∃ t L, g.Run i s w j t L
  unique : ∀ {s e b K}, g.Run i s w e b K → e = j
  showAt : ∀ {s t L}, g.Run i s w j t L →
    (∃ x : line.Entry s t, x.link = L) ∧ L.domain = root s

namespace Screen

def nil (g : System k Γ D) (i : D) : g.Screen i [] i where
  line := empty (g.wire i)
  root _ := whole
  full s := ⟨s,Eq,.nil i s⟩
  unique r := by cases r; rfl
  showAt r := by
    cases r with
    | nil =>
      exact ⟨⟨start (g.wire i) _,start_link (g.wire i) _⟩,funext fun X => propext ⟨fun _ => trivial,fun _ => ⟨X,rfl⟩⟩⟩

variable (d : g.Screen i w j)

theorem covered : d.line.Covers := by
  intro s
  obtain ⟨t,L,h⟩ := d.full s
  exact ⟨t,⟨(d.showAt h).1.choose⟩⟩

def choice (s : g.S i) := (d.full s).choose
def witness (s : g.S i) := (d.showAt (d.full s).choose_spec.choose_spec).1.choose
def word (s : g.S i) := (g.coverage j (d.choice s)).some

theorem acts (s : g.S i) : (d.witness s).link.domain = d.root s := by
  rw [witness,(d.showAt (d.full s).choose_spec.choose_spec).1.choose_spec]
  exact (d.showAt (d.full s).choose_spec.choose_spec).2

def child (u : g.J j) (s : g.S i) :=
  ((d.witness s).step (d.word s) u).link.domain

theorem fork (s : g.S i) : Split (d.root s) (fun u => d.child u s) := by
  rw [← d.acts]
  exact split _ _ (g.control i) d.covered (g.coverage j)

def step (u : g.J j) : g.Screen i (w ++ [g.toD j u]) (g.toD j u) where
  line := d.line.step (g.vertex j) u
  root := d.child u
  full s := by
    obtain ⟨t,L,h⟩ := d.full s
    exact ⟨_,_,h.snoc (g.coverage j t).some u⟩
  unique r := r.last
  showAt := by
    intro s b L h
    obtain ⟨m,t,H,K,r,f,rfl⟩ := h.cut
    obtain rfl := d.unique r
    obtain ⟨x,rfl⟩ := (d.showAt r).1
    refine Run.single u (fun b K => (∃ z : (d.line.step (g.vertex _) u).Entry s b,
      z.link = x.link.comp K) ∧ (x.link.comp K).domain = d.child u s) (fun y => ?_) f
    rw [← composition]
    exact ⟨⟨_,rfl⟩,independent x y (g.control i) d.covered (g.coverage _) _ _ u⟩

end Screen
end Holant.Layout.Path.System
