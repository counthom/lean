import Holant.TiedSites

/-! # Duality and use of an atomic wire under a grouping scheme -/

open Matrix
noncomputable section
namespace Holant.Layout.Tied
open Classical Replica
variable {A B I K : Type} {Γ Δ : Menu}
    {a : Bundle A} {b : Bundle B} {x : A → ℂ} {y : B → ℂ}
variable {r : Scheme K}

def flipMark {X : Type} (m : Mark X) : Mark X := ⟨m.site,!m.sign,m.cell⟩

theorem dual_marks {X : Type} (a : Bundle A) (f : X → A) :
    Layout.marks a.dual f = (Layout.marks a f).map flipMark := by
  induction a with
  | empty => rfl
  | atom => rfl
  | pair a b ha hb =>
    rw [Bundle.dual_pair,Layout.marks,Layout.marks,Multiset.map_add,ha,hb]

theorem replace_flip {X : Type} (m : Mark (X × K)) :
    replace r (flipMark m) = (replace r m).map flipMark := by
  unfold replace flipMark
  change Layout.marks ((r m.site).slots.side (!m.sign)) _ = _
  rw [← side_flip,dual_marks]
  rfl

def dual (p : Pack r a) : Pack r a.dual where
  ι := p.ι
  slots := p.slots.dual
  place := p.place
  law f := by simp only [dual_marks,p.law,Multiset.bind_map,Multiset.map_bind,replace_flip]

theorem uses (s : Site) (l : ∀ p : Pack r a, Live Δ p.slots)
    (u : a.uses s.ι s.name) : Live Δ (r s).slots := by
  induction a with
  | empty => exact False.elim u
  | @atom I n b _ _ =>
    obtain ⟨T,m,_,_⟩ := s
    obtain ⟨rfl,rfl⟩ := u
    cases b
    · have h : Live Δ (r ⟨T,m⟩).slots.dual := l (atom r ⟨T,m⟩ false)
      simpa only [Bundle.dual_dual] using h.dual
    exact l (atom r ⟨T,m⟩ true)
  | pair a b ha hb =>
    rcases u with h|h
    · exact ha (fun p => (l (both p (choose r b))).left) h
    exact hb (fun q => (l (both (choose r a) q)).right) h

end Holant.Layout.Tied
