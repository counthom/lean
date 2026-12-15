import Holant.ChartMaximum

/-!
# Covering even the projections first seen in a future menu

A test projection can be named on a temporary extension. Maximality
there detects a nonzero round trip through a previously chosen chart.
The new converters use only inverse and composition in the current
cones, so the temporary extension is unnecessary in the conclusion.
-/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica
variable {Γ Δ Ω : Menu} {k : Subfield ℂ}
    {A B I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {a : Bundle A} {b : Bundle B} {p q : Port}
namespace Retraction
variable {n : ℕ}

variable {J : Matrix A B ℂ} {L : Matrix B A ℂ}

theorem temporary [IsAlgClosed k] [Nonempty B] (hg : Γ.over k)
    (u : ConeMap k Γ a a (J*L)) (e : L*J = 1) :
    ∃ (Δ : Menu) (d : Retraction k Δ a B), Extends k Γ Δ ∧ d.image = J*L := by
  obtain ⟨z,h⟩ := candidate_at hg u e
  obtain ⟨Δ,t,w,g,b⟩ := z.step (.start hg)
  let r : Chart k Γ a B := ⟨z.T,z.R,Δ,w,t,z.left,g,b⟩
  obtain ⟨T,R,rt,v,p,q⟩ := r.encode u e h
  have ready : Has k Δ w 1 := z.left ▸ HasMap.mul b g
  exact ⟨Δ,⟨w,T,R,rt,p,q,ready⟩,t,v⟩

omit [DecidableEq A] in
theorem Maximal.detect [IsAlgClosed k] [Nonempty B] {c : Fin n → Retraction k Γ a B}
    (h : Maximal c) (hg : Γ.over k) (u : ConeMap k Γ a a (J*L)) (e : L*J = 1) :
    ∃ i, IsUnit ((c i).R * (J*L) * (c i).T) := by
  obtain ⟨Δ,d,t,r⟩ := temporary hg u e
  let f (i) : Retraction k Δ a B :=
    ⟨(c i).wire,(c i).T,(c i).R,(c i).left,(c i).put.keep t,(c i).read.keep t,
      Draw.mono t.keep (c i).ready⟩
  have g : Maximal f := ⟨h.1,fun {_ _} z w l => h.2 z ((Passage.enlarge t).trans w) l⟩
  obtain ⟨i,p⟩ := g.covers t.over d
  rw [r] at p
  exact ⟨i,(isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr p)⟩

omit [DecidableEq A] in
theorem Maximal.encode [IsAlgClosed k] [Nonempty B] {c : Fin n → Retraction k Γ a B}
    (h : Maximal c) (hg : Γ.over k) (u : ConeMap k Γ a a (J*L)) (e : L*J = 1) :
    ∃ i, ∃ E : Matrix A B ℂ, ∃ F : Matrix B A ℂ, F*E = 1 ∧ E*F = J*L ∧
      ConeMap k Γ a (c i).wire E ∧ ConeMap k Γ (c i).wire a F := by
  obtain ⟨i,v⟩ := h.detect hg u e
  obtain ⟨fe,ef⟩ := encodes e v
  exact ⟨i,_,_,fe,ef,u.mul (c i).put,
    (((((c i).read.mul u).mul (c i).put).inverse v).mul (c i).read).mul u⟩

end Retraction

variable {n : ℕ}

theorem Retraction.Maximal.further [IsAlgClosed k] [Nonempty B]
    {c : Fin n → Retraction k Γ p.wire B} (h : Maximal c) (t : Passage k Γ Δ)
    {J : Matrix p.ι B ℂ} {L : Matrix B p.ι ℂ}
    (u : ConeMap k Δ p.wire p.wire (J*L)) (e : L*J = 1) :
    ∃ i, Nonempty (Encoding k Δ p (port (c i).wire) (J*L)) := by
  obtain ⟨d,g,r⟩ := h.move t
  obtain ⟨i,E,F,fe,ef,x,y⟩ := g.encode t.reach.over u e
  rw [r] at x y
  exact ⟨i,⟨E,F,fe,ef,x,y⟩⟩

end Holant.Tower
