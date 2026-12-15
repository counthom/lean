import Holant.GraphBudget

/-! # Exact charge and the number of opposite outcomes -/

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

def charge (D : Diagram X) (p : Port) := Fintype.card (D.Hits p) * units p.size
def rest (D : Diagram X) (p : Port) := ∑ e, units (D.other p e).size

theorem budget_eq (D : Diagram X) (p : Port) : D.budget = D.charge p + D.rest p := by
  have e : D.budget = ∑ i, units (D.sortedTypes p i).size :=
    Fintype.sum_equiv (D.sortEdges p) _ _ (fun i =>
      congrArg (fun r : Port => units r.size) (congrFun (D.sorted p) i))
  rw [e,Fintype.sum_sum_type]
  change (∑ _ : D.Hits p, units p.size) + D.rest p = _
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]
  rfl

namespace MeasuredStep
variable (s : MeasuredStep ps D d) (b : D.Hits p → d.B)

theorem remaining (j : Fusion.Rays d b) :
    (s.branch b j).budget = D.rest p := by
  let r := (s.layers b).choose j
  change (∑ e : D.Hits p ⊕ D.Others p, units (r.types (D.other p) e).size) = D.rest p
  rw [Fintype.sum_sum_type]
  change (∑ i, units (r.dest i).size) + D.rest p = _
  simp [r.size,units]

include s in
theorem enough : Fintype.card (D.Hits p) ≤ D.charge p :=
  Nat.le_mul_of_pos_right _ (units_pos s.large)

theorem decrease_budget (j : Fusion.Rays d b) : (s.branch b j).budget < D.budget := by
  let i := s.hit
  have h := Fintype.card_pos.trans_le s.enough
  rw [s.remaining,D.budget_eq p]
  omega

variable (d)

omit [Fintype X] in
theorem dim_sum : ∑ i, Fintype.card (d.D i) = p.size := by
  have g := congrArg Matrix.trace d.total
  simp only [trace_sum,d.S.into_trace,trace_one,← Nat.cast_sum,Nat.cast_inj] at g
  exact g

omit [Fintype X] in
theorem dim_le (i : d.B) : Fintype.card (d.D i) ≤ p.size :=
  (Finset.single_le_sum (f := fun b => Fintype.card (d.D b)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)).trans_eq (dim_sum d)

omit [Fintype X] in
theorem rays_le : ∑ i, Fintype.card (d.G i) ≤ p.size ^ 2 := by
  have h (i : d.B) : Fintype.card (d.G i) ≤ Fintype.card (d.D i) * p.size := by
    rw [(d.P i).size,pow_two]
    exact Nat.mul_le_mul_left _ (dim_le d i)
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)).trans
  rw [← Finset.sum_mul,dim_sum,pow_two]

theorem outcomes (D : Diagram X) :
    (∑ b : D.Hits p → d.B, Fintype.card (Fusion.Rays d b)) ≤ 4 ^ D.charge p := by
  simp only [Fusion.Rays,Fintype.card_pi]
  rw [← Fintype.prod_sum (fun _ : D.Hits p => fun i => Fintype.card (d.G i)),
    Finset.prod_const, Finset.card_univ,charge,mul_comm,pow_mul]
  exact Nat.pow_le_pow_left ((rays_le d).trans (units_square _)) _

end MeasuredStep
end Diagram
end Holant.Tower
