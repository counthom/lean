import Holant.GraphReindex

/-! # Selecting every occurrence of one port in an arbitrary diagram -/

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
variable (D : Diagram X) (p : Port)

abbrev Hits := {e : D.E // D.W e = p}
abbrev Others := {e : D.E // D.W e ≠ p}

def sortEdges : D.E ≃ D.Hits p ⊕ D.Others p :=
  (Equiv.sumCompl (fun e => D.W e = p)).symm

abbrev other (j : D.Others p) := D.W j.val
abbrev sortedTypes := Fusion.wires (D.Hits p) p (D.other p)
abbrev sortedPorts := Compression.reindex (D.sortEdges p) D.G

theorem sorted : D.W = D.sortedTypes p ∘ D.sortEdges p := by
  funext i
  obtain ⟨j,rfl⟩ := (D.sortEdges p).symm.surjective i
  rw [Function.comp_apply,Equiv.apply_symm_apply]
  cases j with
  | inl t => exact t.property
  | inr t => rfl

theorem sorted_closed : Compression.Closed (D.sortedPorts p) :=
  Compression.Closed.reindex (D.sortEdges p) D.closed

def sortedState : State (D.sortedTypes p) (D.sortedPorts p) :=
  renameState (W := D.W) (G := D.G) (U := D.sortedTypes p)
    (D.sortEdges p) (D.sorted p) D.state

theorem sorted_available (h : Compression.Available k Γ D.state) :
    Compression.Available k Γ (D.sortedState p) :=
  Compression.Available.renameState (W := D.W) (G := D.G) (U := D.sortedTypes p)
    (D.sortEdges p) (D.sorted p) h

theorem sorted_scalar : closedValue (D.sortedState p) = D.scalar :=
  rename_value (W := D.W) (G := D.G) (U := D.sortedTypes p)
    (D.sortEdges p) (D.sorted p) D.state

theorem sorted_potential : (∑ e, (3 : ℕ) ^ (D.sortedTypes p e).size) = D.potential := by
  symm
  exact Fintype.sum_equiv (D.sortEdges p) _ _ (fun i =>
    congrArg (fun r : Port => (3 : ℕ) ^ r.size) (congrFun (D.sorted p) i))

theorem sorted_card :
    Fintype.card (D.Hits p ⊕ D.Others p) = Fintype.card D.E :=
  Fintype.card_congr (D.sortEdges p).symm

def degree (D : Diagram X) := Finset.univ.sup D.arity

theorem arity_le (i : X) : D.arity i ≤ D.degree :=
  Finset.le_sup (f := D.arity) (Finset.mem_univ _)

theorem sorted_degree : Degree (D.sortedPorts p) D.degree := D.arity_le

end Diagram
end Holant.Tower
