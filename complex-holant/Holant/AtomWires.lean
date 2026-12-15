import Holant.AtomEdges

/-! # One summation index per selected edge factor -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Analysis
open Classical Replica Residual Measurement Holant.Layout.Path

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k : Subfield ℂ} {y : Data R N} {a : Analysis k R N y} {n : ℕ}

variable (a) (t : Valid a.closed y)

abbrev Wire (n : ℕ) := {q : a.Strand n // a.mark t q.1.1 = q.1.2}
abbrev SpaceAt {n : ℕ} (w : a.Wire t n) := a.dim n w.val

def wire {i : X} (p : a.LocalEnd n (t.val i)) : a.Wire t n :=
  ⟨key p,a.marked t i p.1⟩

def cable (n : ℕ) : (∀ w : a.Wire t n, a.SpaceAt t w) ≃ (∀ e, a.Cells t n e) where
  toFun x e p := x ⟨⟨a.pieceAt t e,p⟩,rfl⟩
  invFun z w := a.align n w.property (z w.val.1.1) w.val.2
  left_inv x := by
    funext w
    rcases w with ⟨⟨⟨e,s⟩,p⟩,hs⟩
    change a.mark t e = s at hs
    subst s
    rfl
  right_inv _ := rfl

theorem on_cable {i : X} (x : ∀ w : a.Wire t n, a.SpaceAt t w) (p : a.LocalEnd n (t.val i)) :
    a.edgeTuple t n (a.cable t n x) i p = x (a.wire t p) :=
  congrFun ((a.cable t n).left_inv x) (a.wire t p)

theorem wire_sum (n : ℕ) :
    numerical y (selected t.val) = ∑ x : ∀ w : a.Wire t n, a.SpaceAt t w,
      ∏ i, a.components n (t.val i) (fun p => x (a.wire t p)) := by
  rw [a.sum_edges t n,← (a.cable t n).sum_comp]
  exact Finset.sum_congr rfl fun x _ => Finset.prod_congr rfl fun i _ =>
    congrArg (a.components n (t.val i)) (funext (a.on_cable t x))

theorem wire_tip {i : X} (p : a.LocalEnd n (t.val i)) :
    tip p = dart (a.wire t p).val ((N i).sign p.1) := rfl

theorem prescribed (w : a.Wire t n) (b : Bool) : Present t.val (dart w.val b) :=
  w.property.symm.trans (a.signed_mark t (w.val.1.1,b))

theorem locate (d : a.Darts n) (e : Present t.val d) :
    ∃ (i : X) (p : a.LocalEnd n (t.val i)), tip p = d := by
  rcases d with ⟨⟨d,s⟩,p⟩
  obtain ⟨⟨i,j⟩,rfl⟩ := a.closed.surjective d
  have he : s = (N i).sector (t.val i).val j := e.trans (a.closed.at_slot t.val i j)
  subst s
  obtain ⟨q,hq⟩ := (atSign (a := a) (n := n) (site (t.val i) j) ((N i).sign j)).surjective p
  subst p
  exact ⟨i,⟨j,q⟩,rfl⟩

end Holant.Layout.Network.Analysis
