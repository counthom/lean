import Holant.SameProjectors
import Holant.StrandExpansion

/-! # Transporting fullness through a physical split with visible projections -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Refinement
open Classical Replica Residual Compression Tower Strand
variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {G : X → Ports E}
    {k : Subfield ℂ} {Γ : Menu} (d : ∀ i, System (R i).port) 
    (p : LabelsFor k Γ R G) (a : LabelsFor k Γ (old d) G)
    (x : State (physicalTypes R) G)

def Compatible : Prop :=
  ∀ i, Contains (p := (R i).port) (R i).sectors (d i).whole.sectors

variable (h : Compatible d)

abbrev matchBlocks (h : Compatible d) : BlocksOf R (old d) :=
  fun i => reindexBlock (h i)

include h in
theorem equivalent : merge (N := p.node) (matchBlocks d h) a (a.expose x) = p.expose x := by
  rw [merge,a.restore]
  rfl

include h in
theorem reindexed (i : X) (j : (G i).I)
    (f : ∀ s, Returns (p.expose x) i j s) (t : (d ((G i).edge j)).S) :
    Returns (a.expose x) i j t := by
  obtain ⟨s,e⟩ := h ((G i).edge j) t
  rw [← equivalent d p a x h] at f
  exact Refinement.returns (N := p.node) (matchBlocks d h) a
    (readBlock (h _) t ((G i).sign j) s e) (f s)

include h in
theorem split_return (l : ∀ i, (d i).Legal k Γ) (i : X) (j : (G i).I)
    (f : ∀ s, Returns (p.expose x) i j s) (u : (d ((G i).edge j)).K) :
    Returns (expand d G x) i ⟨j,u⟩ () := by
  obtain ⟨b⟩ := choose_labels (R := old d) G (fun e => (l e).shows)
  rw [← expand_eq d G b]
  apply (Strand.separated d b.node (fun w => (b.p w).place.symm.injective)).returns
  exact fun s => strand_return d b.node i j u s (reindexed d p b x h i j f s)

end Holant.Layout.Network.Refinement
