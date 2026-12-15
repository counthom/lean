import Holant.ProgramSplit

/-! # The value at an ordinary terminal with any number of extra lines -/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica Layout Layout.Compression Layout.Network

variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q r : Port}
    {ps qs rs xs ys : List Port} {ls ms : List LineType}
    {X : Type} [Fintype X]

namespace Diagram
variable {D : Diagram X}
open Network.Analysis

theorem Input.cuts (h : Input k Γ ps ls D) (t : Terminal k Γ ps ls) (e : D.E) :
    ∃ z : Layout.Sectors (D.W e).ι, ResidualData k Γ (D.W e).wire z ∧
      (D.Full e ∨ ∀ a, Fintype.card (z.V a) = 1) := by
  rcases h.types e with ⟨m,u⟩|m
  · obtain ⟨i,g⟩ := List.mem_iff_get.mp m
    rw [← g]
    exact ⟨t.sect i,t.tests i,Or.inl u⟩
  obtain ⟨l,m,g⟩ := List.mem_map.mp m
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp m
  rw [← g]
  exact ⟨t.thin i,t.residual (.inr i),Or.inr fun _ => Fintype.card_fin 1⟩

abbrev EdgesOf (D : Diagram X) (s : ∀ e, Layout.Sectors (D.W e).ι) :=
  sectorEdges (W := D.W) s

abbrev labels (D : Diagram X) (k : Subfield ℂ) (Γ : Menu) (s : ∀ e, Layout.Sectors (D.W e).ι) :=
  LabelsFor k Γ (D.EdgesOf s) D.G

def Evaluated (k : Subfield ℂ) (Γ : Menu) (D : Diagram X) : Prop :=
  ∃ (s : ∀ e, Layout.Sectors (D.W e).ι) (_ : ∀ e, ResidualData k Γ (D.W e).wire (s e))
    (d : D.labels k Γ s) (y : Data (D.EdgesOf s) d.node)
    (m : Minimum k ⊤ Γ (D.EdgesOf s) d.node (d.expose D.state) y),
    ((∃ i, IsEmpty (Active y i)) ∧ D.scalar = 0 ∧ ∀ u, Network.value (d.expose D.state) u = 0) ∨
    ∃ g : Network.Regular y, CircuitFormula m D.closed g ∧
      ∃ (n : ℕ) (b : (⟨k,Γ,d.expose D.state,m,g,D.closed⟩ : Analysis ⊤ _ _ y).Stable n),
        D.scalar = ∑ t : Valid (R := D.EdgesOf s) (N := d.node) D.closed y, formula b t

variable [IsAlgClosed k] [ConjField k]

theorem Input.terminal (h : Input k Γ ps ls D) (t : Terminal k Γ ps ls) : Evaluated k Γ D := by
  choose s a r using h.cuts t
  obtain ⟨d⟩ := choose_labels (R := D.EdgesOf s) D.G (fun e => (a e).shown)
  have f : OrdinaryCuts (d.expose D.state) := by
    intro i j
    rcases r ((D.G i).edge j) with u|u
    · left
      intro z
      apply returns_after_sum
      rw [d.restore]
      exact u i j rfl
    exact Or.inr u
  obtain ⟨y,m,w⟩ := (d.family h.available D.closed a).ordinary t.over t.free f D.closed
  refine ⟨s,a,d,y,m,?_⟩
  rcases w with ⟨i,v⟩|⟨g,b⟩
  · exact Or.inl ⟨i,(d.total D.state).symm.trans (Finset.sum_eq_zero fun u _ => v u),v⟩
  refine Or.inr ⟨g,b,?_⟩
  obtain ⟨n,l,_,_,e,_⟩ := b
  refine ⟨n,l,(d.total D.state).symm.trans ?_⟩
  simpa only [one_mul] using e (fun _ => 1)

end Diagram
end Holant.Tower
