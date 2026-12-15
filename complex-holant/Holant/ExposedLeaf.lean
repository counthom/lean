import Holant.ExposeValue

/-!
# The residual walk formula directly from unlabelled vertices

Every exposed word here is constructed from the input table by the
prescribed projections. No additional return hypothesis or physical
availability of an independently supplied family is required.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Network
open Classical Replica Residual Compression Measurement

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {G : X → Ports E}
    {k : Subfield ℂ} {Γ Δ : Menu} {x : State (physicalTypes R) G}
open Analysis

def SumFormula {N : X → Node R} (z : Data R N) (c : Closed R N) (k : Subfield ℂ) (Γ : Menu)
    (value : ℂ) : Prop :=
  ∃ (y : Data R N) (m : Minimum k ⊤ Γ R N z y) (s : Supported y),
    CircuitFormula m c s.regular ∧
    ∃ (n : ℕ) (h : (⟨k,Γ,z,m,s.regular,c⟩ : Analysis ⊤ R N y).Stable n),
      value = ∑ t : Valid c y, formula h t

variable [IsAlgClosed k] [ConjField k]

theorem LabelsFor.formula (d : LabelsFor k Γ R G) (h : Available k Γ x)
    (c : Compression.Closed G) (f : FullCuts x)
    (r : ∀ e, ResidualData k Γ (R e).port.wire (R e).sectors)
    (hg : Γ.over k) (hq : NoQ k Γ) :
    SumFormula (d.expose x) c k Γ (closedValue x) := by
  obtain ⟨y,m,s,g⟩ := (d.family h c r).circuits hg hq (d.returns f) c
  refine ⟨y,m,s,g,?_⟩
  obtain ⟨n,t,_,_,w,_⟩ := g
  refine ⟨n,t,?_⟩
  rw [← d.total]
  simpa only [one_mul] using w (fun _ => 1)

end Holant.Layout.Network

namespace Holant.Layout.Compression
open Classical Replica Network

variable {E X : Type} [Fintype E] [Fintype X] {W : E → Tower.Port} {G : X → Ports E}
    {k : Subfield ℂ} {Γ Δ : Menu} {x : State W G}

abbrev sectorEdges {W : E → Tower.Port} (s : ∀ e, Sectors (W e).ι) : E → Edge :=
  fun e => ⟨W e,s e⟩

def WalkEvaluation (k : Subfield ℂ) (Γ : Menu) (c : Closed G) (x : State W G) :=
  ∃ (s : ∀ e, Sectors (W e).ι), (∀ e, ResidualData k Γ (W e).wire (s e)) ∧
    ∃ d : LabelsFor k Γ (sectorEdges (W := W) s) G, SumFormula (d.expose x) c k Γ (closedValue x)

variable [IsAlgClosed k] [ConjField k]

theorem Available.walks (h : Available k Γ x) (c : Closed G) (f : FullCuts x)
    (r : ∀ e, ∃ s, ResidualData k Γ (W e).wire s) (hg : Γ.over k) (hq : NoQ k Γ) :
    WalkEvaluation k Γ c x := by
  choose s a using r
  let R := sectorEdges (W := W) s
  obtain ⟨d⟩ := choose_labels (R := R) G (fun e => (a e).shown)
  exact ⟨s,a,d,d.formula h c f a hg hq⟩

end Holant.Layout.Compression
