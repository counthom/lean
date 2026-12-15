import Holant.PhaseSectors

/-! # The sum of the sector dimensions and the recursive weight -/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement Layout Reversed

variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q : Port}

theorem weight_map (xs : List Port) : weight xs = (xs.map (fun p => Diagram.units p.size)).sum := by
  induction xs with
  | nil => rfl
  | cons p xs ih => simp [weight,ih]

variable {A : Type} [Fintype A] [DecidableEq A]
  (s : Layout.Sectors A) (u : ∀ i, Bundle (s.V i))

def children : List Port := Finset.univ.toList.map (fun i => port (u i))

theorem mem_children {q} : q ∈ children s u ↔ ∃ i, port (u i) = q := by
  simp [children]

theorem weight_children : weight (children s u) ≤ Diagram.units (Fintype.card A) := by
  rw [weight_map,children,List.map_map,Finset.sum_map_toList,← s.card,Fintype.card_sigma]
  exact Diagram.units_sum (fun i => Fintype.card (s.V i)) Finset.univ

theorem Prepared.ready {s : Layout.Sectors p.ι} {u : ∀ i, Bundle (s.V i)}
    (h : Prepared k Γ p s u) : Ready k Γ (children s u) := by
  intro q hq
  obtain ⟨i,rfl⟩ := (mem_children _ _).mp hq
  exact h.wire i

end Holant.Tower
