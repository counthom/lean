import Holant.GraphAtoms

/-! # Reading the two continued names on the same matrix algebra -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Analysis
open Classical Replica Residual Holant.Layout.Path

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k : Subfield ℂ} {y : Data R N} (a : Analysis k R N y) (n : ℕ)

def Stable := ∀ m ≥ n, a.paths.tree.fixed m
theorem stabilizes : ∃ n, a.Stable n := a.paths.stable

variable {a n}

def long (d : a.Darts n) (m : ℕ) :=
  a.paths.tree.label d.1 (n+m) (a.paths.tree.extend (front d) m)

def first (d : a.Darts n) := long d 1 0

def part (d : a.Darts n) := a.joint d.1 d.2.val

theorem included (d : a.Darts n) : ∀ X, part d X → a.future d.1 (List.ofFn (long d 0)) X :=
  fun _ h => h.1

theorem long_eq (h : a.Stable n) (d : a.Darts n) (m : ℕ) :
    a.future d.1 (List.ofFn (long d m)) = a.future d.1 (List.ofFn (long d 0)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have he := Path.System.fixed_part (g := a.paths) (h (n+m) (by omega)) d.1
      (a.paths.tree.extend (front d) (m+1))
    erw [a.paths.tree.extend_step (front d) m] at he
    exact he.trans ih

theorem compact (h : a.Stable n) (d : a.Darts n) (m : ℕ) (X) (hx : part d X) :
    a.future d.1 (List.ofFn (long d m)) X := by
  rw [long_eq h]
  exact included d X hx

theorem unique_label (h : a.Stable n) (d : a.Darts n) (m : ℕ)
    (w : Fin (n+m) → E × Bool)
    (he : ∀ X, part d X → a.future d.1 (List.ofFn w) X) : long d m = w := by
  by_contra hn
  apply ((a.atoms d.1 n).simple d.2).noncomm d.2.property
  exact fun X Y hx hy =>
    a.paths.commute d.1.1 d.1.2 _ _ hn X Y (compact h d m X hx) (he _ hy)

theorem first_real (h : a.Stable n) (d : a.Darts n) :
    a.paths.feasible d.1.1 d.1.2 (List.ofFn (long d 1)) := by
  by_contra he
  have hh := Path.System.infeasible he
  have hg := ((a.atoms d.1 n).simple d.2).large (a.front_simple _ _) (compact h d 1) d.2.property
  have heq : a.future d.1 (List.ofFn (long d 1)) = scalars := hh
  rw [heq,degree_scalars] at hg
  omega

theorem extends_first (h : a.Stable n) (d : a.Darts n) :
    ∃ (z : Root R) (L : Link (Space d.1) (Space z)), z.1 = first d ∧ a.Pass d.1 z L := by
  have he := first_real h d
  rw [List.ofFn_succ] at he
  refine a.outgoing d.1 ⟨he,fun hc => ?_⟩
  exact ((a.atoms d.1 n).simple d.2).noncomm d.2.property
    (fun X Y _ _ => scalar_comm (line_scalar hc X) Y)

end Holant.Layout.Network.Analysis
