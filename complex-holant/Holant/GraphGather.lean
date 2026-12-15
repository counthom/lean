import Holant.GraphExpansion

/-! # Concatenating the paths at an occupied measurement -/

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
namespace Expansion
variable {a : ℕ} (f : Expansion k Γ X)

variable (s : MeasuredStep ps D d)
    (g : ∀ b : D.Hits p → d.B, Fusion.Rays d b → Expansion k Γ X)

def gather : Expansion k Γ X where
  Path := Σ b, Σ j, (g b j).Path
  graph z := (g z.1 z.2.1).graph z.2.2
  leaf z := (g z.1 z.2.1).leaf z.2.2
  divisor z := (g z.1 z.2.1).divisor z.2.2 * s.amount z.1

theorem value_gather :
    (gather s g).value = ∑ b, (∑ j, (g b j).value) / s.divisor b := by
  unfold value gather
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro b _
  rw [Fintype.sum_sigma,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.cast_mul,s.amount_cast,div_div]

theorem count_gather : (gather s g).count = ∑ b, ∑ j, (g b j).count := by
  unfold count gather
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun _ _ => Fintype.sum_sigma _

theorem bound_gather (u : p.size ≤ a)
    (v : ∀ b j, (g b j).Bound a (s.branch b j).budget) : (gather s g).Bound a D.budget := by
  have t (b j) : (g b j).Bound a (D.rest p) := by
    rw [← s.remaining b j]
    exact v b j
  refine ⟨?_,?_,?_⟩
  · rw [count_gather, D.budget_eq p,pow_add]
    apply (Finset.sum_le_sum (s := Finset.univ) fun b _ =>
      Finset.sum_le_sum (s := Finset.univ) (fun j _ => (t b j).size)).trans
    simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,← Finset.sum_mul]
    exact Nat.mul_le_mul_right _ (MeasuredStep.outcomes d D)
  · rintro ⟨b,j,i⟩
    exact (v b j).left i |>.trans (s.decrease_budget b j).le
  rintro ⟨b,j,i⟩
  apply (((t b j).allowed i).mul (s.denominator b u)).enlarge
  change D.rest p - ((g b j).graph i).budget + D.charge p ≤ D.budget - ((g b j).graph i).budget
  have := (t b j).left i
  rw [D.budget_eq p]
  omega

end Expansion
end Diagram
end Holant.Tower
