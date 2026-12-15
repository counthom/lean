import Holant.GraphGather

/-!
# Flattening any valid calculation by reading its constructors

The only paths are those that actually occur in the supplied tree.
Each positive integer divisor is the product along that path.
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

namespace Calculation

def expand : {full : Bool} → {D : Diagram X} → Calculation P full D → Expansion k Γ X
  | _,_,.zero _ _ => .empty
  | _,_,.compress _ _ n => n.expand
  | _,_,.walks _ w => .single w
  | _,_,.split _ _ _ _ _ n => n.expand
  | _,_,.measure _ _ s _ n => .gather s (fun b j => (n b j).expand)

theorem value_expand (t : Calculation P full D) : t.expand.value = t.eval := by
  induction t with
  | zero => exact Expansion.value_empty
  | compress _ _ _ ih => exact ih
  | walks _ w => exact Expansion.value_single w
  | split _ _ _ _ _ _ ih => exact ih
  | measure _ _ s _ n ih =>
    rw [expand,Expansion.value_gather,eval]
    exact Finset.sum_congr rfl fun b _ => congrArg (· / s.divisor b)
      (Finset.sum_congr rfl fun j _ => ih b j)

theorem bound_expand (t : Calculation P full D) (u : ∀ p ∈ ps, p.size ≤ n) :
    t.expand.Bound n D.budget := by
  induction t with
  | zero => exact Expansion.bound_empty
  | compress _ s _ ih => exact ih.more s.budget
  | walks _ w => exact Expansion.bound_single w
  | split h _ f _ g _ ih =>
    exact ih.more (f.step h P.ops.closed.ready g).1.budget.le
  | measure _ m s _ _ ih => exact Expansion.bound_gather s _ (u _ m) ih

theorem tight (t : Calculation P full D) :
    t.height ≤ 2 * D.budget + if full then 0 else 1 := by
  induction t with
  | zero => exact Nat.zero_le _
  | compress _ s _ ih =>
    rw [height]
    have := s.budget
    simp only [ite_true, Bool.false_eq_true,ite_false] at ih ⊢
    omega
  | walks => exact Nat.zero_le _
  | split h _ f _ u _ ih =>
    rw [height]
    have := (f.step h P.ops.closed.ready u).1.budget
    omega
  | @measure D p d h m s w n ih =>
    have g (b : D.Hits p → d.B) (j : Fusion.Rays d b) :
        (n b j).height < 2 * D.budget := by
      have := s.decrease_budget b j
      have l := ih b j
      simp only [Bool.false_eq_true,ite_false] at l
      omega
    rw [height,ite_eq_left rfl,add_zero]
    have r := g (Classical.arbitrary _) (Classical.arbitrary _)
    apply Nat.succ_le_of_lt
    apply (Finset.sup_lt_iff (lt_of_le_of_lt bot_le r)).mpr
    intro b _
    exact (Finset.sup_lt_iff (lt_of_le_of_lt bot_le r)).mpr fun j _ => g b j

end Calculation
end Diagram
end Holant.Tower
