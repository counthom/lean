import Holant.GraphCorrespondence

/-!
# Actual assignments on the common set of projected routes

An assignment can select a route only in its entirety. If it does,
it determines exactly one oriented factor at each position.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Network
open Classical Replica Residual Holant.Layout.Path

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k : Subfield ℂ} {y : Data R N} {a : Analysis k R N y} {n : ℕ}

omit [Fintype E] [Fintype X] in
theorem Closed.Match.reverse {c : Closed R N} {t : Choice N} (h : c.Match t) (d : E × Bool) :
    c.chosen t (rev d) = c.chosen t d := by
  rcases d with ⟨e,b⟩
  cases b
  · exact h e
  exact (h e).symm

theorem Closed.at_slot (c : Closed R N) (t : LiveChoice y) (i : X) (j : (N i).I) :
    c.chosen (selected t) (toward R N i j) = (N i).sector (t i).val j :=
  c.byEdge_apply (D := fun e => (R e).sectors.I) (atPort (selected t)) ⟨i,j⟩

namespace Analysis

def Present (t : LiveChoice y) (d : a.Darts n) :=
  d.1.2 = a.closed.chosen (selected t) d.1.1

theorem Present.sector {t : LiveChoice y} {d f : a.Darts n}
    (p : Present t d) (q : Present t f) (e : d.1.1 = f.1.1) : d.1 = f.1 := by
  have he (r : a.Darts n) (h : Present t r) :
      r.1 = (⟨r.1.1,a.closed.chosen (selected t) r.1.1⟩ : Root R) :=
    congrArg (Sigma.mk r.1.1) h
  exact (he d p).trans ((congrArg (fun u => (⟨u,a.closed.chosen (selected t) u⟩ : Root R)) e).trans
    (he f q).symm)

theorem Present.flip {t : LiveChoice y} (ht : a.closed.Match (selected t)) {d : a.Darts n}
    (p : Present t d) : Present t (Analysis.flip d) := p.trans (ht.reverse _).symm

theorem here_present (t : LiveChoice y) (i : X) (j : (N i).I)
    (p : a.Atom (here i j (t i)) n) : Present t (a := a) (n := n) ⟨_,p⟩ :=
  (a.closed.at_slot t i j).symm

theorem at_exit (h : a.Stable n) (i : X) (j : (N i).I) (t : Active y i)
    (p : a.Atom (here i j t) n) :
    ∃ l, away R N i j l = first (a := a) (n := n) ⟨_,p⟩ := by
  have e := first_real h ⟨_,p⟩
  rw [List.ofFn_succ] at e
  exact a.available i j _ e.uncons.1

theorem assignment_step (h : a.Stable n) (t : LiveChoice y)
    (ht : a.closed.Match (selected t)) (d : a.Darts n) (e : Present t d) :
    ∃ f, Present t f ∧ Related d f := by
  rcases d with ⟨⟨d,s⟩,p⟩
  obtain ⟨⟨i,j⟩,rfl⟩ := a.closed.surjective d
  have he : s = (N i).sector (t i).val j := e.trans (a.closed.at_slot t i j)
  subst s
  obtain ⟨l,hl⟩ := at_exit h i j (t i) p
  have hs := a.pass i j (t i) l
  obtain ⟨b,hb⟩ := hs.advance h p hl.symm
  exact ⟨⟨_,b⟩,(a.closed.at_slot t i l.val).symm.trans (ht.reverse _).symm,_,hs,hb⟩

abbrev routes (h : a.Stable n) := (halves h).names

theorem assignment (h : a.Stable n) (t : LiveChoice y)
    (ht : a.closed.Match (selected t)) (c : Cycles (routes h).perm) :
    (¬ ∃ d : a.Darts n, Present t d ∧ cycle (routes h).perm ((routes h).name d) = c) ∨
    ∀ x : (routes h).Name, cycle (routes h).perm x = c →
      ∃! d : a.Darts n, Present t d ∧ (routes h).name d = x :=
  (halves h).assignment (Present t) (fun _ _ p q e => Present.sector p q e)
    (assignment_step h t ht) c

theorem period_budget (h : a.Stable n) :
    (∑ c : Cycles (routes h).perm, Function.minimalPeriod (routes h).perm c.out) ≤
      ∑ x : Root R, Nat.log 2 (Fintype.card (Space x)) := by
  have he := sector_period_bound (routes h) (fun x p => degree (a.joint x p.val))
    (fun _ p => p.property)
  refine he.trans_eq (Finset.sum_congr rfl fun x _ => ?_)
  rw [(a.atoms x n).size,degree_whole]

end Analysis
end Holant.Layout.Network
