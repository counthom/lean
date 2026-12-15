import Holant.GraphTermCount

/-! # The entire list of walks at a leaf has bounded total period -/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica Layout Layout.Compression Layout.Network

variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q r : Port}
    {ps qs rs xs ys : List Port} {ls ms : List LineType}
    {X : Type} [Fintype X]

namespace Diagram
variable {D : Diagram X}
open Measurement Compression.Fusion
variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {v : J → J ⊕ J → ℤ}
    {d : Device k Γ p.wire v}
variable {P : Policy k Γ v ps} {full : Bool}
variable {m n : ℕ} {T : Diagram X}
open Residual Network.Analysis Holant.Layout.Path
namespace WalkSum
variable (w : WalkSum k Γ D)

def periods :=
  ∑ c : Cycles (routes w.stable).perm, Function.minimalPeriod (routes w.stable).perm c.out

theorem at_edge (e : D.E) :
    (∑ i, Nat.log 2 (Fintype.card ((w.sectors e).V i))) ≤ units (D.W e).size := by
  have g : (∑ i, Nat.log 2 (Fintype.card ((w.sectors e).V i))) <
      ∑ i, Fintype.card ((w.sectors e).V i) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ =>
      Nat.log_lt_self _ Fintype.card_ne_zero)
  rw [← Fintype.card_sigma,(w.sectors e).card] at g
  exact Nat.le_of_lt_succ (g.trans_le (units_rank _))

theorem periods_le : w.periods ≤ 2 * D.budget := by
  apply (period_budget w.stable).trans
  rw [Fintype.sum_sigma,Fintype.sum_prod_type,budget,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Fintype.sum_bool,two_mul]
  exact Nat.add_le_add (w.at_edge i) (w.at_edge i)

end WalkSum
end Diagram
end Holant.Tower
