import Holant.AtomEnds

/-! # The matrix transfer on the factors of a word -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Analysis
open Classical Replica Residual Measurement Holant.Layout.Path

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k : Subfield ℂ} {y : Data R N} {a : Analysis k R N y} {n : ℕ}

variable {i : X} {t : Active y i} {p q : a.LocalEnd n t}

abbrev physical (p : a.LocalEnd n t) :=
  representation (site t p.1) ((N i).sign p.1) p.2

def exchange (p q : a.LocalEnd n t) (A : Sq (a.dim n (key p))) (B : Sq (a.dim n (key q))) :=
  Moves (row R N y i t.val) p.1 q.1 ((physical p).repr A) ((physical q).repr B)

theorem exchange_moves (A B) (e : exchange p q A B) :
    Moves (a.components n t) p q A B :=
  entries_moves (fun j => a.basis n (site t j) ((N i).sign j)) e

theorem physical_realizes (p : a.LocalEnd n t) : Realizes (physical p) (part (tip p)) :=
  represents (key p) ((N i).sign p.1)

theorem exchange_of_isom {l : Neighbour p.1} {r : a.axisAt n (site t l.val)}
    (e : Isom (motion i p.1 t l) (part (tip p)) (part (flip (tip (a := a) (n := n)
      (t := t) ⟨l.val,r⟩)))) : BothWays (exchange p ⟨l.val,r⟩) := by
  let q : a.LocalEnd n t := ⟨l.val,r⟩
  have hp := physical_realizes p
  have hq := physical_realizes q
  rw [flip_part] at e
  constructor
  · intro A
    obtain ⟨B,hb,hm⟩ := e.forward ((physical p).repr A) ((hp.image _).mpr ⟨A,rfl⟩)
    obtain ⟨C,hC⟩ := (hq.image Bᵀ).mp hm
    refine ⟨C,?_⟩
    change Moves (row R N y i t.val) p.1 q.1 ((physical p).repr A) ((physical q).repr C)
    rw [hC]
    exact hb
  · intro B
    have hh : Holant.Layout.Path.dual (part (tip q)) ((physical q).repr B)ᵀ := by
      unfold Holant.Layout.Path.dual
      exact (hq.image _).mpr ⟨B,rfl⟩
    obtain ⟨A,ha,hm⟩ := e.backward _ hh
    obtain ⟨C,rfl⟩ := (hp.image A).mp hm
    refine ⟨C,?_⟩
    change Moves (row R N y i t.val) p.1 q.1 ((physical p).repr C) ((physical q).repr B)ᵀᵀ at ha
    rw [transpose_transpose] at ha
    exact ha

theorem flip_at_sign (u : Piece R) (b : Bool) (p : a.axisAt n u) :
    flipAt (atSign u b p) = atSign u (!b) p := by cases b <;> rfl

theorem transition (h : a.Stable n) (p : a.LocalEnd n t) :
    ∃ q : a.LocalEnd n t, q.1 ≠ p.1 ∧ Related (tip p) (flip (tip q)) ∧ BothWays (exchange p q) := by
  obtain ⟨l,hl⟩ := at_exit h i p.1 t (tip p).2
  have hs := a.pass i p.1 t l
  obtain ⟨b,hb⟩ := hs.advance h (tip p).2 hl.symm
  obtain ⟨r,rfl⟩ := (atSign (a := a) (n := n) (site t l.val) (!((N i).sign l.val))).surjective b
  let q : a.LocalEnd n t := ⟨l.val,r⟩
  have eq : Isom (motion i p.1 t l) (part (tip p)) (part (flip (tip q))) := by
    change Isom _ _ (a.joint (back (here i l.val t))
      (flipAt (atSign (site t l.val) ((N i).sign l.val) r)).val)
    rw [flip_at_sign]
    exact hb
  exact ⟨q,l.property,⟨_,hs,eq⟩,exchange_of_isom eq⟩

end Holant.Layout.Network.Analysis
