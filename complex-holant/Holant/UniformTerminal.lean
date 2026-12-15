import Holant.UniformBounds

/-! # One terminal sector system per type, selected before the graph -/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement Layout Reversed
variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q : Port}
    {ps qs rs xs ys : List Port} {ls ms ns : List LineType} {d : ℕ}
variable {X : Type} [Fintype X] {D : Diagram X} {m n : ℕ}
open Compression Network

namespace Terminal
variable (t : Terminal k Γ ps ls)

theorem resolve (p : Port) (h : p ∈ ps ∨ p ∈ ls.map LineType.port) :
    ∃ z : Layout.Sectors p.ι, ResidualData k Γ p.wire z ∧
      (p ∉ ls.map LineType.port ∨ ∀ a, Fintype.card (z.V a) = 1) ∧
      ∃ i, (⟨p,z⟩ : Edge) = t.edge i := by
  by_cases b : p ∈ ls.map LineType.port
  · obtain ⟨l,m,rfl⟩ := List.mem_map.mp b
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp m
    exact ⟨t.thin i,t.residual (.inr i),Or.inr fun _ => Fintype.card_fin 1,.inr i,rfl⟩
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (h.resolve_right b)
  exact ⟨t.sect i,t.tests i,Or.inl b,.inl i,rfl⟩

variable (h : Diagram.Input k Γ ps ls D)

def cuts (e : D.E) : Layout.Sectors (D.W e).ι :=
  (t.resolve (D.W e) (Schedule.known h e)).choose

theorem selected (e : D.E) :
    ResidualData k Γ (D.W e).wire (t.cuts h e) ∧
      (D.Full e ∨ ∀ a, Fintype.card ((t.cuts h e).V a) = 1) ∧
      ∃ i, (⟨D.W e,t.cuts h e⟩ : Edge) = t.edge i := by
  have v := (t.resolve (D.W e) (Schedule.known h e)).choose_spec
  exact ⟨v.1,v.2.1.imp_left (fun g => ((h.types e).resolve_right g).2),v.2.2⟩

theorem ordinary (p : D.labels k Γ (t.cuts h)) : OrdinaryCuts (p.expose D.state) := by
  intro i j
  rcases (t.selected h ((D.G i).edge j)).2.1 with u|u
  · left
    intro z
    apply returns_after_sum
    rw [p.restore]
    exact u i j rfl
  exact Or.inr u

end Terminal
end Holant.Tower
