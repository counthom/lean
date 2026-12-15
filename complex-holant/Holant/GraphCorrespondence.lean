import Holant.GraphShift

/-!
# Transport of the two infinite path names

A second name for the same nontrivial factor would make all its elements
commute. This identifies each finite prefix of the transported name.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Analysis
open Classical Replica Residual Holant.Layout.Path

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k : Subfield ℂ} {y : Data R N} {a : Analysis k R N y} {n : ℕ}

def Related (d f : a.Darts n) :=
  ∃ L, a.Pass d.1 f.1 L ∧ Isom L (part d) (part f)

theorem successor (h : a.Stable n) (d : a.Darts n) : ∃ f, Related d f := by
  obtain ⟨z,L,he,p⟩ := extends_first h d
  obtain ⟨b,hb⟩ := p.advance h d.2 he.symm
  exact ⟨⟨z,b⟩,L,p,hb⟩

theorem flip_part (d : a.Darts n) : part (flip d) = dual (part d) := flip_at d.2

variable {d f : a.Darts n}

theorem Related.reverse (e : Related d f) : Related (flip f) (flip d) := by
  obtain ⟨L,h,t⟩ := e
  refine ⟨L.back,h.reverse,h.faithful.back,?_,?_⟩
  · intro X hx
    rw [flip_part] at hx
    obtain ⟨Y,g,b⟩ := t.backward _ hx
    exact ⟨Yᵀ,g,by rw [flip_part]; exact b⟩
  · intro Y hy
    rw [flip_part] at hy
    obtain ⟨X,g,b⟩ := t.forward _ hy
    exact ⟨Xᵀ,g,by rw [flip_part]; exact b⟩

theorem Related.string (h : a.Stable n) (e : Related d f) (m : ℕ) :
    long d (m+1) = prepend f.1.1 (long f m) := by
  obtain ⟨L,p,t⟩ := e
  apply unique_label h
  intro X hx
  obtain ⟨Y,g,b⟩ := t.forward _ hx
  rw [prepend_eq]
  exact (p.next _ _).mpr ⟨Y,g,compact h f m Y b⟩

def correspondence (h : a.Stable n) (e : Related d f) :
    a.paths.tree.Correspondence (front d) f.1.1 (front f) where
  relates m x y := x = a.paths.tree.extend (front d) (m+1) ∧ y = a.paths.tree.extend (front f) m
  first := ⟨rfl,rfl⟩
  keep := by
    rintro m _ _ ⟨rfl,rfl⟩
    exact e.string h m
  lift := by
    rintro m _ _ ⟨rfl,rfl⟩
    exact ⟨_,_,⟨rfl,rfl⟩,a.paths.tree.extend_step _ _,a.paths.tree.extend_step _ _⟩

def halves (h : a.Stable n) : Halves a.paths.tree n (a.Darts n) where
  stable := h
  edge := fun x => x.1
  opposite := back
  rev := rev
  involution := rev_rev
  free := rev_ne
  reverse _ := rfl
  root := Sigma.fst
  flip := flip
  twice := twice
  back _ := rfl
  front := front
  unique := unique
  step := Related
  exists_step := successor h
  backward _ _ e := e.reverse
  distinct _ _ e := e.choose_spec.1.straight
  transfer _ _ e := correspondence h e

end Holant.Layout.Network.Analysis
