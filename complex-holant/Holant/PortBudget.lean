import Holant.ClosedPorts

/-!
# Paying for a whole list of charts at either child of a split

The radix depends on the original dimension bound alone. It is
chosen to dominate two lists of charts, including the two child
ports themselves.
-/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica
variable {Γ Δ Ω : Menu} {k : Subfield ℂ}
    {A B I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {a : Bundle A} {b : Bundle B} {p q : Port}
variable {ps qs : List Port} {r : Port}
open Measurement
variable {d : ℕ} {xs ys zs : List Port} {b c : Port}

def radix (d : ℕ) := (1 + allowance d) + (1 + allowance d) + 1
def budget (d : ℕ) (ps : List Port) := (ps.map fun p => radix d ^ p.size).sum

theorem chart_allowance (h : p.size ≤ d) : chartBound p ≤ allowance d :=
  rankCost_mono h (fun _ => 1)

structure Pool (k : Subfield ℂ) (Γ : Menu) (d : ℕ) (p : Port) (ps : List Port) : Prop where
  root : p ∈ ps
  sizes : ∀ q ∈ ps, q.size ≤ p.size
  count : ps.length ≤ 1 + allowance d
  closed : ClosedPorts k Γ ps

theorem Pool.move (g : Pool k Γ d p ps) (e : Passage k Γ Δ) : Pool k Δ d p ps :=
  ⟨g.root,g.sizes,g.count,g.closed.later e⟩

theorem make_pool [IsAlgClosed k] (hg : Γ.over k) (s : p.size ≤ d) (hp : Has k Γ p.wire 1) :
    ∃ Δ ps, Passage k Γ Δ ∧ Pool k Δ d p ps := by
  obtain ⟨Δ,ps,e,a,n,_⟩ := future_atlas hg p
  refine ⟨Δ,p :: ps,e,List.mem_cons_self,?_,?_,?_,?_⟩
  · intro z hz
    rcases List.mem_cons.mp hz with rfl|u
    · exact le_rfl
    exact a.sizes z u
  · rw [List.length_cons,add_comm]
    exact Nat.add_le_add_left (n.trans (chart_allowance s)) _
  · intro z hz
    rcases List.mem_cons.mp hz with rfl|u
    · exact e.identity hp
    exact a.ready z u
  intro Ω t z hz P v i w
  have r : ∃ q ∈ ps, Nonempty (Encoding k Ω z q P) := by
    rcases List.mem_cons.mp hz with rfl|u
    · exact (a.future t).covers _ v i w
    exact a.closed.covers t z u P v i w
  obtain ⟨q,hq,g⟩ := r
  exact ⟨q,List.mem_cons_of_mem _ hq,g⟩

theorem budget_append : budget d (ps ++ qs) = budget d ps + budget d qs := by simp [budget]

theorem budget_limit {l : ℕ} (u : ∀ p ∈ ps, p.size ≤ l) :
    budget d ps ≤ ps.length * radix d ^ l := by
  induction ps with
  | nil => simp [budget]
  | cons p ps ih =>
    rw [List.length_cons,add_mul,one_mul,add_comm]
    simp only [budget,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (Nat.pow_le_pow_right (by unfold radix; omega) (u p List.mem_cons_self))
      (ih fun q m => u q (List.mem_cons_of_mem _ m))

theorem Pool.bound (a : Pool k Γ d q qs) (u : q.size < p.size) :
    budget d qs ≤ (1 + allowance d) * radix d ^ (p.size - 1) := by
  have g : ∀ z ∈ qs, z.size ≤ p.size - 1 :=
    fun z h => Nat.le_sub_one_of_lt ((a.sizes z h).trans_lt u)
  exact (budget_limit g).trans (Nat.mul_le_mul_right _ a.count)

theorem split_budget (a : Pool k Γ d q qs) (z : Pool k Γ d b zs)
    (u : q.size < p.size) (v : b.size < p.size) (xs ys : List Port) :
    budget d (xs ++ qs ++ zs ++ ys) < budget d (xs ++ p :: ys) := by
  have g : budget d qs + budget d zs < radix d ^ p.size := by
    have n : 0 < radix d := by unfold radix; omega
    refine (Nat.add_le_add (a.bound u) (z.bound v)).trans_lt ?_
    rw [← add_mul,show p.size = p.size - 1 + 1 by omega]
    rw [Nat.add_sub_cancel,pow_succ,mul_comm (radix d ^ _)]
    exact Nat.mul_lt_mul_of_pos_right (by unfold radix; omega) (pow_pos n _)
  have f : budget d (p :: ys) = radix d ^ p.size + budget d ys := by simp [budget]
  simp only [budget_append,f]
  omega

end Holant.Tower
