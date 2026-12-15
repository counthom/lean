import Holant.StrandFull

/-! # The new graph has precisely two occurrences of every strand -/

open Matrix
noncomputable section
namespace Holant.Layout.Strand
open Classical Replica Residual Reversed Tower Network

variable {E X : Type} {W : E → Port}
open Compression

variable (d : ∀ e, System (W e)) (G : X → Ports E)

abbrev outTypes (a : SplitEdges d) := (d a.1).part a.2

abbrev divide (i : X) : Ports (SplitEdges d) where
  I := Σ j, (d ((G i).edge j)).K
  edge a := ⟨(G i).edge a.1,a.2⟩
  sign a := (G i).sign a.1

theorem closed (c : Compression.Closed G) : Compression.Closed (divide d G) := by
  constructor
  · rintro ⟨i,j,k⟩ ⟨a,b,r⟩ h
    obtain ⟨e,s⟩ := Prod.mk.inj h
    have f : (⟨i,j⟩ : Addr G) = ⟨a,b⟩ := c.injective (Prod.ext (congrArg Sigma.fst e) s)
    cases f
    have u : k = r := eq_of_heq (Sigma.mk.inj e).2
    cases u
    rfl
  rintro ⟨⟨e,k⟩,s⟩
  obtain ⟨⟨i,j⟩,h⟩ := c.surjective (e,s)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  exact ⟨⟨i,j,k⟩,rfl⟩

abbrev fibers (i : X) (j : (G i).I) (k : (d ((G i).edge j)).K) :=
  ((d ((G i).edge j)).part k).ι

abbrev cabling {p : Port} (T : System p) := ∀ j, (T.part j).ι

/-- Only the coordinates of this intermediate type enter the summation.
Actual drawings use the separate signed strands. -/
abbrev cableType (e : E) := port (Bundle.atom (cabling (d e)) 0 true)

variable [Fintype E] [Fintype X]

def flatten (z : State (cableType d) G) : State (outTypes d) (divide d G) :=
  pack _ _ (fun i => tensor z i ∘ collect (fibers d G i))

theorem flatten_value (z : State (cableType d) G) :
    closedValue (flatten d G z) = closedValue z := by
  rw [closedValue,closedValue,flatten,tensor_pack,contraction,contraction]
  let : DecidableEq (Σ e, (d e).K) := Classical.typeDecidableEq _
  apply Fintype.sum_equiv (collect (fun e k => ((d e).part k).ι))
  intro x
  rfl

theorem flat_full {N : X → Node (old d)}
    (h : ∀ i, Function.Injective (N i).sector) {x : Before d N} (f : FullCuts x) :
    FullCuts (collapse (ungroup d N x)) :=
  ((separated d N h).full_iff).mpr (full d N f)

end Holant.Layout.Strand
