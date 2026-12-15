import Holant.GraphCross

/-!
# Two-sided factors exhaust the original space

Move the centre up to the end of one half of the string. The sum of
choices on the other half is then governed by the ordinary branching
law at that end. This proves the product formula for the intersections.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Analysis
open Classical Replica Residual Holant.Layout.Path

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k : Subfield ℂ} {y : Data R N} (a : Analysis k R N y)
    (x : Root R) (u v : List (E × Bool))

theorem past_degree : degree (a.past x v) = degree (a.future (back x) v) :=
  (a.front_simple (back x) v).dualize.2

theorem flip_degree : degree (a.cross (back x) v u) = degree (a.cross x u v) :=
  (congrArg degree (a.cross_flip x u v)).trans (a.cross_simple x u v).dualize.2

theorem branches :
    (∏ e, degree (a.cross x u (v ++ [e]))) = degree (a.cross x u v) := by
  induction u generalizing x v with
  | nil =>
    simp_rw [cross_nil,past_degree]
    exact (a.paths.branching _ _ v).size
  | cons e u ih =>
    by_cases h : a.Viable x (e :: u)
    · obtain ⟨z,L,rfl,hz⟩ := a.outgoing x h
      rw [hz.degree]
      exact (Finset.prod_congr rfl fun b _ => hz.degree u (v ++ [b])).trans (ih z (rev x.1 :: v))
    simp_rw [fun w => a.cross_dead x _ w h,degree_scalars,Finset.prod_const_one]

theorem further (n : ℕ) :
    (∏ w : Fin n → E × Bool, degree (a.cross x u (v ++ List.ofFn w))) =
      degree (a.cross x u v) := by
  induction n with
  | zero => rw [Fintype.prod_unique,List.ofFn_zero,List.append_nil]
  | succ n ih =>
    rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => E × Bool)).prod_comp
      (fun w => degree (a.cross x u (v ++ List.ofFn w))),Fintype.prod_prod_type,Finset.prod_comm]
    refine Eq.trans ?_ ih
    refine Finset.prod_congr rfl fun w _ => ?_
    change (∏ e, degree (a.cross x u (v ++ List.ofFn (Path.System.extend w e)))) = _
    simp_rw [Path.System.letters,← List.append_assoc]
    exact a.branches _ _ _

abbrev Pair (E : Type) (n : ℕ) := (Fin n → E × Bool) × (Fin n → E × Bool)

def joint {n : ℕ} (p : Pair E n) := a.cross x (List.ofFn p.1) (List.ofFn p.2)

theorem product (n : ℕ) :
    (∏ p : Pair E n, degree (a.joint x p)) = Fintype.card (Space x) := by
  rw [Fintype.prod_prod_type]
  refine Eq.trans ?_ (a.paths.total x.1 x.2 n)
  refine Finset.prod_congr rfl fun w _ => ?_
  have he := a.further x (List.ofFn w) [] n
  simp only [List.nil_append,nil_cross] at he
  exact he

theorem commute {n : ℕ} (p q : Pair E n) (he : p ≠ q) (M B : Sq (Space x))
    (hm : a.joint x p M) (hb : a.joint x q B) : M * B = B * M := by
  by_cases e : p.1 = q.1
  · have ne : p.2 ≠ q.2 := fun t => he (Prod.ext e t)
    have h := a.paths.commute (back x).1 x.2 p.2 q.2 ne _ _ hm.2 hb.2
    exact Matrix.transpose_injective (by rw [transpose_mul,transpose_mul]; exact h.symm)
  exact a.paths.commute x.1 x.2 _ _ e M B hm.1 hb.1

theorem refine_both (n : ℕ) : Path.Split whole (fun p : Pair E n => a.joint x p) where
  simple _ := a.cross_simple _ _ _
  sub _ _ _ := trivial
  commute := a.commute x
  size := (a.product x n).trans degree_whole.symm

end Holant.Layout.Network.Analysis
