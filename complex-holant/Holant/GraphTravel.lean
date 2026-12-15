import Holant.GraphPass

/-! # Realizing both directions of any nontrivial projected continuation -/

open Matrix
noncomputable section
namespace Holant.Layout.Path
open Classical

variable {P A : Type} [Fintype P] [DecidableEq P] [Fintype A] [DecidableEq A] {L : Link P A}

def Link.back (L : Link P A) : Link A P := fun X Y => L Yᵀ Xᵀ

theorem Faithful.back (h : Faithful L) : Faithful L.back where
  left f g := Matrix.transpose_injective (h.right f g)
  right f g := Matrix.transpose_injective (h.left f g)
  scalar := by intro z; rw [Link.back,transpose_smul,transpose_smul,transpose_one,transpose_one]; exact h.scalar z
  mul := by
    intro X Y B C f g
    rw [Link.back,transpose_mul,transpose_mul]
    exact h.mul g f
  add := by
    intro X Y B C f g
    rw [Link.back,transpose_add,transpose_add]
    exact h.add f g

end Holant.Layout.Path

namespace Holant.Layout.Network.Analysis
open Classical Replica Residual Holant.Layout.Path

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k : Subfield ℂ} {y : Data R N} {a : Analysis k R N y}
    {x z : Root R} {L : Link (Space x) (Space z)}

theorem Pass.reverse (h : a.Pass x z L) : a.Pass (back z) (back x) L.back := by
  refine ⟨h.faithful.back,?_,?_,?_⟩
  · intro e
    exact h.straight ((rev_rev z.1).symm.trans e.symm)
  · intro w B
    refine (h.prev w Bᵀ).trans ?_
    exact ⟨fun ⟨A,t,e⟩ => ⟨Aᵀ,t,e⟩,fun ⟨A,t,e⟩ => ⟨Aᵀ,t,e⟩⟩
  · intro w A
    rw [a.past_back,show rev (back z).1 = z.1 from rev_rev _]
    refine (h.next w Aᵀ).trans ?_
    simp only [a.past_back]
    exact ⟨fun ⟨B,t,e⟩ => ⟨Bᵀ,t,e⟩,fun ⟨B,t,e⟩ => ⟨Bᵀ,t,e⟩⟩

theorem available (a : Analysis k R N y) (i : X) (j : (N i).I) (e : E × Bool)
    (h : ∃ u, a.paths.toD (toward R N i j) u = e) : ∃ l, away R N i j l = e := by
  change ∃ u, (a.fans (address R N ⟨i,j⟩)).dest u = e at h
  rw [a.read] at h
  exact h

def Viable (a : Analysis k R N y) (x : Root R) (w : List (E × Bool)) :=
  a.paths.feasible x.1 x.2 w ∧ Fintype.card (Space x) ≠ 1

theorem outgoing (a : Analysis k R N y) (x : Root R) {e : E × Bool} {w : List (E × Bool)}
    (h : a.Viable x (e :: w)) :
    ∃ (z : Root R) (L : Link (Space x) (Space z)), z.1 = e ∧ a.Pass x z L := by
  rcases x with ⟨d,s⟩
  obtain ⟨⟨i,j⟩,rfl⟩ := a.closed.surjective d
  obtain ⟨l,rfl⟩ := a.available i j e h.1.uncons.1
  obtain ⟨⟨t,ht⟩⟩ := a.regular.hit i j s h.2
  subst s
  exact ⟨_,_,rfl,a.pass i j t l⟩

end Holant.Layout.Network.Analysis
