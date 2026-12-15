import Holant.UniformVisits

/-! # Explicit bounds on the sum of walk periods and the number of terms -/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement Layout Reversed
variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q : Port}
    {ps qs rs xs ys : List Port} {ls ms ns : List LineType} {d : ℕ}
variable {X : Type} [Fintype X] {D : Diagram X} {m n a b : ℕ}
open Compression Network Network.Faces

namespace Diagram
open Residual Network.Analysis Holant.Layout.Path

namespace WalkSum
variable (w : WalkSum k Γ D) (v : ∀ i, (D.W i).size ≤ a)
include v

theorem assignment_count : Fintype.card w.Assignments ≤ a ^ Fintype.card D.E := by
  apply (Fintype.card_le_of_injective _ w.colours_injective).trans
  exact section_count (D.EdgesOf w.sectors) v

theorem incidence (e : D.E) :
    (∑ i, Nat.log 2 (Fintype.card ((w.sectors e).V i))) ≤ a - 1 := by
  have g : (∑ i, Nat.log 2 (Fintype.card ((w.sectors e).V i))) <
      ∑ i, Fintype.card ((w.sectors e).V i) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun _ _ =>
      Nat.log_lt_self _ Fintype.card_ne_zero)
  rw [← Fintype.card_sigma,(w.sectors e).card] at g
  exact Nat.le_sub_one_of_lt (g.trans_le (v e))

theorem total_periods : w.periods ≤ 2 * Fintype.card D.E * (a-1) := by
  have t : w.periods ≤ ∑ _ : D.E, 2 * (a-1) := by
    apply (period_budget w.stable).trans
    rw [Fintype.sum_sigma,Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro i _
    rw [Fintype.sum_bool,two_mul]
    exact Nat.add_le_add (w.incidence v i) (w.incidence v i)
  simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,← mul_assoc,
    mul_comm (Fintype.card D.E) 2] using t

end WalkSum

namespace Expansion
variable {u : Expansion k Γ X}

theorem Cost.terms (h : u.Cost a b) (p : 0 < a) (s : u.Shape n m) :
    Fintype.card u.Terms ≤ a ^ (b+n) := by
  unfold Terms
  rw [Fintype.card_sigma,pow_add]
  have v i := ((u.leaf i).assignment_count (h.width i)).trans
    (Nat.pow_le_pow_right p (s.edges i))
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => v i)).trans
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_right _ h.paths

theorem Cost.periods (h : u.Cost a b) (s : u.Shape n m) (i : u.Path) :
    (u.leaf i).periods ≤ 2 * n * (a-1) :=
  ((u.leaf i).total_periods (h.width i)).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (s.edges i)))

end Expansion
end Diagram
end Holant.Tower
