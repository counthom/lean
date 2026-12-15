import Holant.PathZero

/-!
# Projected paths and all their compatible labels

The alphabet consists of directed incidences. No sector or label is
recorded in a projected path. A run retains its exact transport relation.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Path
open Classical Replica Residual

variable {k : Subfield ℂ} {Γ : Menu} {D E F G : Type}

theorem Link.comp_id (h : Link D E) : h.comp Eq = h := by
  funext X Y
  simp [Link.comp]

theorem Link.id_comp (h : Link D E) : Link.comp Eq h = h := by
  funext X Y
  simp [Link.comp]

theorem Link.assoc (h : Link D E) (g : Link E F) (e : Link F G) :
    (h.comp g).comp e = h.comp (g.comp e) := by
  funext X Y
  exact propext ⟨fun ⟨v,⟨u,a,b⟩,c⟩ => ⟨u,a,v,b,c⟩,fun ⟨u,a,v,b,c⟩ => ⟨v,⟨u,a,b⟩,c⟩⟩

structure System (k : Subfield ℂ) (Γ : Menu) (D : Type) where
  pt : D → Point
  J : D → Type
  [jf : ∀ i, Fintype (J i)]
  [jd : ∀ i, DecidableEq (J i)]
  toD : ∀ i, J i → D
  inj : ∀ i, Function.Injective (toD i)
  vertex : ∀ i, Branch k Γ (pt i) (fun u => pt (toD i u))
  coverage : ∀ i, (vertex i).Covers
  control : ∀ i, SlotControl k Γ (pt i).w (pt i).E
  wire : ∀ i, Has k Γ (pt i).w 1

attribute [instance] System.jf System.jd

namespace System
variable (g : System k Γ D)
abbrev S (i : D) := (g.pt i).S
abbrev V (i : D) := (g.pt i).V
abbrev Local (i : D) (s : g.S i) := (g.vertex i).Entry s

inductive Run : (i : D) → (s : g.S i) → List D → (j : D) → (t : g.S j) →
    Link (g.V i s) (g.V j t) → Prop where
  | nil (i : D) (s : g.S i) : Run i s [] i s (Eq : Link (g.V i s) (g.V i s))
  | cons {i j : D} {s : g.S i} {t : g.S j} {w : List D} (a : g.Local i s) (u : g.J i)
      {L : Link (g.V (g.toD i u) (a.mark u)) (g.V j t)}
      (r : Run (g.toD i u) (a.mark u) w j t L) :
      Run i s (g.toD i u :: w) j t ((a.link u).comp L)

variable {g} {i j : D} {s : g.S i} {t : g.S j} {w : List D}
  {L : Link (g.V i s) (g.V j t)}

theorem Run.snoc (r : g.Run i s w j t L) (a : g.Local j t) (u : g.J j) :
    g.Run i s (w ++ [g.toD j u]) (g.toD j u) (a.mark u) (L.comp (a.link u)) := by
  induction r with
  | nil =>
    rw [Link.id_comp,← Link.comp_id (a.link u)]
    exact .cons a u (.nil _ _)
  | cons v b _ ih =>
    rw [Link.assoc]
    exact .cons v b (ih a u)

theorem Run.last {e : D} (r : g.Run i s (w ++ [e]) j t L) : j = e := by
  induction w generalizing i with
  | nil =>
    cases r with
    | cons _ _ r => cases r; rfl
  | cons a w ih =>
    cases r with
    | cons _ _ r => exact ih r

theorem Run.cut {e : D} (r : g.Run i s (w ++ [e]) j t L) :
    ∃ (m : D) (b : g.S m) (H : Link (g.V i s) (g.V m b)) (K : Link (g.V m b) (g.V j t)),
      g.Run i s w m b H ∧ g.Run m b [e] j t K ∧ L = H.comp K := by
  induction w generalizing i with
  | nil => exact ⟨i,s,Eq,L,.nil i s,r,(Link.id_comp _).symm⟩
  | cons a w ih =>
    cases r with
    | cons v u r =>
      obtain ⟨m,b,H,K,h,k,rfl⟩ := ih r
      exact ⟨m,b,(v.link u).comp H,K,.cons v u h,k,(Link.assoc _ _ _).symm⟩

end System
end Holant.Layout.Path
