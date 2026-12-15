import Holant.GraphCharges

/-! # All divisors come from products of physical dimensions -/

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

structure Denominator (d n a : ℕ) : Prop where
  pos : 0 < a
  le : a ≤ 2 ^ n
  divides : a ∣ d.factorial ^ n

namespace Denominator
variable {e a b : ℕ}

theorem one : Denominator e n 1 := ⟨by decide,Nat.succ_le_of_lt (by positivity),one_dvd _⟩

theorem enlarge (h : Denominator e m a) (l : m ≤ n) : Denominator e n a :=
  ⟨h.pos,h.le.trans (Nat.pow_le_pow_right (by decide) l),dvd_trans h.divides (pow_dvd_pow _ l)⟩

theorem mul (h : Denominator e m a) (g : Denominator e n b) :
    Denominator e (m + n) (a * b) := by
  refine ⟨Nat.mul_pos h.pos g.pos,?_,?_⟩
  · rw [pow_add]
    exact Nat.mul_le_mul h.le g.le
  rw [pow_add]
  exact mul_dvd_mul h.divides g.divides

end Denominator

namespace MeasuredStep
variable (s : MeasuredStep ps D d) (b : D.Hits p → d.B)

abbrev cycles := (s.layers b).arrangement.starts
def amount := ∏ i : s.cycles b, Fintype.card (d.D (b i.val))

theorem amount_cast : (s.amount b : ℂ) = s.divisor b := by
  rw [amount,Nat.cast_prod]
  rfl

theorem denominator (h : p.size ≤ n) : Denominator n (D.charge p) (s.amount b) := by
  have g : Fintype.card (s.cycles b) ≤ Fintype.card (D.Hits p) :=
    Fintype.card_subtype_le _
  refine ⟨Finset.prod_pos (fun i _ => Fintype.card_pos),?_,?_⟩
  · apply (Finset.prod_le_prod (s := Finset.univ) (fun i _ =>
      (dim_le d (b (i : s.cycles b).val)).trans (units_pow _))).trans
    rw [Finset.prod_const, Finset.card_univ, ← pow_mul, charge, mul_comm]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ g)
  have f : s.amount b ∣ ∏ _i : s.cycles b, n.factorial :=
    Finset.prod_dvd_prod_of_dvd _ _ fun i _ =>
      Nat.dvd_factorial Fintype.card_pos ((dim_le d (b i.val)).trans h)
  rw [Finset.prod_const, Finset.card_univ] at f
  exact dvd_trans f (pow_dvd_pow _ (g.trans s.enough))

end MeasuredStep
end Diagram
end Holant.Tower
