import Holant.GraphRecursion

/-!
# An edge weight charging nothing to lines

Splitting a port spends at least one unit. A measurement spends the
sum of all weights of the selected edges at once. The same weight
controls the exponent in a bound for the number of outcomes.
-/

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

def budget (D : Diagram X) : ℕ := ∑ e, units (D.W e).size

theorem SupportedOn.budget (h : SupportedOn k Γ ps D) (s : ∀ p ∈ ps, p.size ≤ n) :
    D.budget ≤ Fintype.card D.E * units n := by
  apply (Finset.sum_le_sum (s := Finset.univ)
    (fun e _ => units_mono (s _ (h.2 e)))).trans
  simp

theorem CompressionStep.budget (h : CompressionStep k Γ ps D T) : T.budget ≤ D.budget := by
  obtain ⟨V,J,L,_,rfl,u⟩ := h
  refine Finset.sum_le_sum (fun e _ => units_mono ?_)
  exact (u e).elim (fun w => (congrArg Port.size w).le) le_of_lt

open Strand

omit [Fintype X] in
theorem fork_units (t : System p) (a : ∀ i, t.part i = q ∨ t.part i = r)
    (c : Fintype.card t.K = 2) (u : q.size < p.size) (w : r.size < p.size) :
    ∑ i, units (t.part i).size < units p.size := by
  have g : ∀ i, (t.part i).size ≤ p.size - 1 := by
    intro i
    rcases a i with h|h <;> rw [h] <;> omega
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => units_mono (g i))).trans_lt
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,c]
  have l : 0 < q.size := Fintype.card_pos
  conv_rhs => rw [show p.size = p.size - 1 + 1 by omega,units_step (by omega)]
  exact Nat.lt_succ_self _

theorem ForkStep.budget (h : ForkStep k Γ ps D T) : T.budget < D.budget := by
  obtain ⟨p,q,r,_,s,⟨i,o⟩,_,_,u,w,_,z,b,rfl⟩ := h
  have y (e : D.E) (f : D.W e = p) :
      ∑ j, units ((s e).part j).size < units (D.W e).size :=
    fork_units (s e) (z e f).2 (z e f).1 (f.symm ▸ u) (f.symm ▸ w)
  change (∑ e : Σ e, (s e).K, units ((s e.1).part e.2).size) < _
  rw [Fintype.sum_sigma]
  refine Finset.sum_lt_sum ?_ ⟨i,Finset.mem_univ _,y i o⟩
  intro e _
  by_cases f : D.W e = p
  · exact (y e f).le
  change ∑ j : (s e).K, units ((s e).part j).size ≤ units (D.W e).size
  rw [b e f]
  change ∑ _ : Unit, units (D.W e).size ≤ _
  rw [Fintype.sum_unique]

end Diagram
end Holant.Tower
