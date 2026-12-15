import Holant.SheetSupport
import Holant.GraphMeasure

/-!
# Graphs for both measurements at the same occupied type

The two branches share the sector tuple, the device, the list of
available diagrams and the code. Nonzero support is tested by a sum
over all aligned outcomes. Individual nonzero outcomes could cancel.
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
namespace MeasuredStep
variable (s : MeasuredStep ps D d) (b : D.Hits p → d.B)

def copies := (Sheets.make_copies d s.large s.installed (D.sorted_available p s.source.1)).some

abbrev supportBranch (j : Sheets.Words d b) :=
  s.copies.child (D.sorted_closed p) b j

theorem support_available (j : Sheets.Words d b) :
    SupportedOn k Γ ps (s.supportBranch b j) :=
  s.copies.supported _ _ (fun i => s.source.2 i.val) s.ready j

theorem support_arity (j : Sheets.Words d b) (i : X) :
    (s.supportBranch b j).arity i ≤ Fintype.card (J ⊕ J) * D.arity i :=
  s.copies.arity _ _ _ i

theorem support_edges (j : Sheets.Words d b) :
    Fintype.card (s.supportBranch b j).E ≤ Fintype.card (J ⊕ J) * Fintype.card D.E := by
  change Fintype.card (D.Hits p ⊕ (J ⊕ J) × D.Others p) ≤ _
  have h := D.sorted_card p
  rw [Fintype.card_sum] at h
  rw [← h,Fintype.card_sum,Fintype.card_prod,mul_add]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ Fintype.card_pos) _

abbrev contribution := sectorValue d b (Fusion.cut (D.sorted_closed p) (D.sortedState p))

theorem both_branches :
    (∑ j, (s.supportBranch b j).scalar) = contribution (d := d) (D := D) b ^
      Fintype.card (J ⊕ J) ∧ s.divisor b ≠ 0 ∧
    contribution (d := d) (D := D) b = (∑ j, (s.branch b j).scalar) / s.divisor b :=
  ⟨s.copies.power _ b,s.divisor_ne b,(s.layers b).sum⟩

theorem support_iff :
    (∑ j, (s.supportBranch b j).scalar) ≠ 0 ↔
      contribution (d := d) (D := D) b ≠ 0 := by
  rw [(s.both_branches b).1, Ne, Ne, pow_eq_zero_iff (Fintype.card_ne_zero)]

theorem active (h : contribution (d := d) (D := D) b ≠ 0) :
    (∃ j, (s.supportBranch b j).scalar ≠ 0) ∧ (∃ j, (s.branch b j).scalar ≠ 0) := by
  constructor
  · exact Finset.exists_ne_zero_of_sum_ne_zero ((s.support_iff b).mpr h) |>.imp fun _ t => t.2
  by_contra! h0
  exact h (((s.both_branches b).2.2).trans (by simp [h0]))

end MeasuredStep
end Diagram
end Holant.Tower
