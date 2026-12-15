import Holant.EquippedInputs

/-!
# An integer measure on the actual graph

This counts each edge, including parallel edges. A smaller type may
come back many times. Its weight is charged to the edge that produced
it. Thus the bound in this file can depend on the input graph.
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
open Strand Measurement
variable {d : ℕ} {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {v : J → J ⊕ J → ℤ}

def potential (D : Diagram X) : ℕ := ∑ e, 3 ^ (D.W e).size

theorem SupportedOn.bound (h : SupportedOn k Γ ps D) (s : ∀ p ∈ ps, p.size ≤ d) :
    D.potential ≤ Fintype.card D.E * 3 ^ d := by
  apply (Finset.sum_le_sum (s := Finset.univ)
    (fun e _ => Nat.pow_le_pow_right (by decide : 0 < 3) (s _ (h.2 e)))).trans
  simp

theorem CompressionStep.bound {T : Diagram X} (h : CompressionStep k Γ ps D T) :
    T.potential ≤ D.potential := by
  obtain ⟨V,J,L,_,rfl,u⟩ := h
  refine Finset.sum_le_sum (fun e _ => Nat.pow_le_pow_right (by decide : 0 < 3) ?_)
  exact (u e).elim (fun w => (congrArg Port.size w).le) le_of_lt

theorem Input.all (h : Input k Γ ps [] D) (e : D.E) : D.W e ∈ ps ∧ D.Full e :=
  (h.types e).resolve_right (by simp)

theorem Input.supported (h : Input k Γ ps [] D) : SupportedOn k Γ ps D :=
  ⟨h.available,fun e => (h.all e).1⟩

theorem Input.full (h : Input k Γ ps [] D) : FullCuts D.state :=
  fun i j _ => (h.all ((D.G i).edge j)).2 i j rfl

theorem Input.finish [IsAlgClosed k] [ConjField k] (h : Input k Γ ps [] D)
    (hg : Γ.over k) (hq : NoQ k Γ) (r : ∀ e, ResidualWire k Γ (D.W e).wire) :
    WalkEvaluation k Γ D.closed D.state :=
  h.available.walks D.closed h.full (fun e => sector_data (r e)) hg hq

omit [Fintype X] in
theorem fork_drop (t : System p) (a : ∀ i, t.part i = q ∨ t.part i = r)
    (c : Fintype.card t.K ≤ 2) (u : q.size < p.size) (w : r.size < p.size) :
    ∑ i, 3 ^ (t.part i).size < (3 : ℕ) ^ p.size := by
  have g : ∀ i, (t.part i).size ≤ p.size - 1 := by
    intro i
    rcases a i with h|h <;> rw [h] <;> omega
  apply (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => Nat.pow_le_pow_right (by decide : 0 < 3) (g i))).trans_lt
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]
  refine (Nat.mul_le_mul_right _ c).trans_lt ?_
  conv_rhs => rw [show p.size = p.size - 1 + 1 by omega,pow_succ,mul_comm]
  exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)

end Diagram
end Holant.Tower
