import Holant.ChartFuture
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Counting a collection of charts with a fixed cost per rank

Rank zero is absent. At rank r the number of charts is at most
the square of the number of r-element subsets of the domain.
-/

noncomputable section
namespace Holant.Tower
open Classical

def rankCost (d : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range d, d.choose (i+1) ^ 2 * f (i+1)

def allowance (d : ℕ) := rankCost d (fun _ => 1)
def chartBound (p : Port) := allowance p.size
def depthBound (d : ℕ) := rankCost d Diagram.units

theorem allowance_succ (d : ℕ) : allowance d + 1 = (2 * d).choose d := by
  rw [← Nat.sum_range_choose_sq,Finset.sum_range_succ']
  simp [allowance,rankCost]

theorem rankCost_mono {m n : ℕ} (h : m ≤ n) (f : ℕ → ℕ) : rankCost m f ≤ rankCost n f := by
  unfold rankCost
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    (fun _ _ _ => Nat.zero_le _))
  exact Finset.sum_le_sum fun i _ =>
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.choose_le_choose (i+1) h) _)

theorem rankCost_eq (p : Port) (f : ℕ → ℕ) :
    rankCost p.size f =
      ∑ r : PositiveRanks p, p.size.choose r.val.val ^ 2 * f r.val.val := by
  let e : Fin p.size ≃ PositiveRanks p :=
    ⟨fun i => ⟨i.succ,Nat.succ_pos _⟩,
      fun i => ⟨i.val.val - 1,by have := i.property; have := i.val.isLt; omega⟩,
      fun i => Fin.ext (by simp),
      fun i => Subtype.ext (Fin.ext (by have := i.property; simp; omega))⟩
  rw [rankCost,← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

theorem chart_cost (p : Port) (n : PositiveRanks p → ℕ)
    (loc : (Σ r, Fin (n r)) → Port) (u : ∀ i, (loc i).size = i.1.val.val)
    (v : ∀ r, n r ≤ p.size.choose r.val.val ^ 2) (f : ℕ → ℕ) :
    ((Finset.univ.toList.map loc).map (fun q => f q.size)).sum ≤ rankCost p.size f := by
  rw [List.map_map,Finset.sum_map_toList,rankCost_eq,Fintype.sum_sigma]
  simp only [Function.comp_apply,u,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  exact Finset.sum_le_sum fun r _ => Nat.mul_le_mul_right _ (v r)

end Holant.Tower
