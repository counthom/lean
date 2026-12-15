import Holant.MixedRows

/-! # The grouped network allows old line ports with no return hypothesis -/

open Matrix
noncomputable section
namespace Holant.Layout.Tied.Grouped
open Classical Replica Residual Network Tower Compression Compression.Sheets
variable {K M U X : Type} [Fintype K] [DecidableEq K] [Fintype M] [Fintype U]
    [Fintype X] {R : M ⊕ U → Edge} {N : X → Node R} {x : Data R N}

def RetainedOrdinary (x : Data R N) :=
  ∀ i j, retained ((N i).edge j) →
    (∀ s, Returns x i j s) ∨ ∀ s, Fintype.card ((edgeAt N i j).V s) = 1

omit [Fintype M] [Fintype U] in
theorem thin_kept (R : M ⊕ U → Edge) (e : M ⊕ U) (t : CopiesAt K e)
    (a : retained e) (l : ∀ s, Fintype.card ((R e).sectors.V s) = 1) :
    ∀ s, Fintype.card ((wires K R (Sheets.edge e t)).sectors.V s) = 1 := by
  cases e
  · exact a.elim
  exact l

theorem ordinary (K : Type) [Fintype K] [DecidableEq K] (h : RetainedOrdinary x) :
    RetainedOrdinary (stack K x) := by
  rintro i ⟨j,t⟩ e
  have a := (retained_edge ((N i).edge j) t).mp e
  rcases h i j a with f|l
  · left
    intro s
    obtain ⟨b,rfl⟩ := (pick R ((N i).edge j) t).surjective s
    exact returns (focus R _ t b a) (f b)
  exact Or.inr (thin_kept R _ t a l)

end Holant.Layout.Tied.Grouped
