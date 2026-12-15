import Holant.GraphBothBranches
import Holant.GraphRecursion

/-!
# Deciding which sector values to keep by the aligned calculation

Only the sums of the aligned calculations enter the support test.
Each calculation starts on the same list as the original diagram.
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
namespace MeasuredStep
variable (s : MeasuredStep ps D d) (b : D.Hits p → d.B)

abbrev Tests (P : Policy k Γ v ps) :=
  ∀ c j, Calculation P false (s.supportBranch c j)

theorem tests [IsAlgClosed k] [ConjField k] (P : Policy k Γ v ps) :
    Nonempty (s.Tests P) :=
  ⟨fun c j => (calculate P false _ (s.support_available c j)).some⟩

variable (t : s.Tests P)

theorem test_height {r : ℕ} (a : ∀ p ∈ ps, p.size ≤ r) (j : Sheets.Words d b) :
    (t b j).height ≤ 2 * (Fintype.card (J ⊕ J) * Fintype.card D.E * 3 ^ r) + 1 := by
  apply (t b j).bound.trans
  refine Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _
  exact ((s.support_available b j).bound a).trans (Nat.mul_le_mul_right _ (s.support_edges b j))

def test := ∑ j, (t b j).eval

theorem test_eq :
    s.test b t = contribution (d := d) (D := D) b ^ Fintype.card (J ⊕ J) := by
  unfold test
  simp_rw [Calculation.correct]
  exact (s.both_branches b).1

theorem keep_iff :
    s.test b t ≠ 0 ↔ contribution (d := d) (D := D) b ≠ 0 := by
  rw [s.test_eq,Ne,Ne,pow_eq_zero_iff (Fintype.card_ne_zero)]

theorem witness (h : s.test b t ≠ 0) : ∃ j, (t b j).eval ≠ 0 :=
  (Finset.exists_ne_zero_of_sum_ne_zero h).imp fun _ c => c.2

theorem value_on_support
    (n : ∀ c j, Calculation P false (s.branch c j)) :
    D.scalar = ∑ c ∈ Finset.univ.filter (fun c => s.test c t ≠ 0),
      (∑ j, (n c j).eval) / s.divisor c := by
  simp_rw [Calculation.correct]
  rw [s.total]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro c hc h
  have z : ¬ s.test c t ≠ 0 := fun u => h (Finset.mem_filter.mpr ⟨hc,u⟩)
  rw [s.keep_iff] at z
  exact (s.layers c).sum.symm.trans (not_not.mp z)

end MeasuredStep
end Diagram
end Holant.Tower
