import Holant.GraphCalculation

/-! # A bound on the height including every recompression -/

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

def allowance (full : Bool) (D : Diagram X) : ℕ :=
  2 * D.potential + if full then 0 else 1

theorem allowance_start {T : Diagram X} (s : CompressionStep k Γ ps D T) :
    allowance true T < allowance false D := by
  have := s.bound
  simp only [allowance,ite_true,Bool.false_eq_true,ite_false]
  omega

theorem allowance_step {T : Diagram X} (s : T.potential < D.potential) (b : Bool) :
    allowance b T < allowance true D := by
  unfold allowance
  split <;> simp only [ite_true] <;> omega

namespace Calculation

def height : {full : Bool} → {D : Diagram X} → Calculation P full D → ℕ
  | _,_,.zero _ _ => 0
  | _,_,.compress _ _ n => n.height + 1
  | _,_,.walks _ _ => 0
  | _,_,.split _ _ _ _ _ n => n.height + 1
  | _,_,.measure _ _ _ _ n =>
    Finset.univ.sup (fun b => Finset.univ.sup (fun j => (n b j).height)) + 1

theorem bound (t : Calculation P full D) : t.height ≤ allowance full D := by
  induction t with
  | zero => exact Nat.zero_le _
  | compress _ s _ ih => exact Nat.succ_le_of_lt (ih.trans_lt (allowance_start s))
  | walks => exact Nat.zero_le _
  | split h _ f _ u _ ih =>
    have g := (f.step h P.ops.closed.ready u).2.2.2.2
    exact Nat.succ_le_of_lt (ih.trans_lt (allowance_step g true))
  | @measure D p d h m s w n ih =>
    have g (b : D.Hits p → d.B) (j : Fusion.Rays d b) :
        (n b j).height < allowance true D :=
      (ih b j).trans_lt (allowance_step (s.decrease b j) false)
    rw [height]
    have r := g (Classical.arbitrary _) (Classical.arbitrary _)
    apply Nat.succ_le_of_lt
    apply (Finset.sup_lt_iff (lt_of_le_of_lt bot_le r)).mpr
    intro b _
    exact (Finset.sup_lt_iff (lt_of_le_of_lt bot_le r)).mpr fun j _ => g b j

end Calculation
end Diagram
end Holant.Tower
