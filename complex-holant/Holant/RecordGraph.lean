import Holant.RecordTypes

/-! # Eliminating the exposed labels by a physical graph with recorded lines -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Compression Tower Measurement Strand
variable {Γ : Menu} {k : Subfield ℂ} {ls : List LineType} {ps : List Port} {C : Edge}
    {M U X : Type} [Fintype M] [Fintype U] [Fintype X] {A : M → Edge} {Q : U → Port}
    {G : X → Ports (M ⊕ U)}
variable {E : Type} [Fintype E] {R : E → Edge} {H : X → Ports E}
    (c : Compression.Closed H)
    (m : LabelsFor k Γ R H) (x : State (physicalTypes R) H)

abbrev unlabelled (c : Compression.Closed H) (x : State (physicalTypes R) H) : Diagram X :=
  ⟨E,physicalTypes R,H,c,x⟩

/-- All recorded incidences arise by dividing the very same exposed graph.
The strand system refines the old sector presentation at each edge. -/
def Recording (k : Subfield ℂ) (Γ : Menu) (c : Compression.Closed H)
    (x : State (physicalTypes R) H) (B : Diagram X) : Prop :=
  ∃ d : ∀ e, System (R e).port, (∀ e, (d e).Legal k Γ) ∧
    (∀ e, Refinement.Contains (p := (R e).port) (R e).sectors (d e).whole.sectors) ∧
    (∀ e, Fintype.card (d e).K ≤ 2) ∧ B = (unlabelled (R := R) c x).divide d

theorem Recording.scalar {B : Diagram X} (r : Recording (R := R) k Γ c x B) :
    B.scalar = closedValue x := by
  obtain ⟨d,l,_,_,rfl⟩ := r
  exact expand_value d H l c x

def SplitAt (ps : List Port) (ls : List LineType) (e : E) :=
  ∃ T : System (R e).port, T.Legal k Γ ∧
    Refinement.Contains (p := (R e).port) (R e).sectors T.whole.sectors ∧
    Fintype.card T.K ≤ 2 ∧
    ∀ a, (T.part a ∈ ps ∧ ∀ i j, (H i).edge j = e → ∀ s, Returns (m.expose x) i j s) ∨
      T.part a ∈ ls.map LineType.port

theorem SplitAt.line (e : E) (h : Recorded k Γ ls (R e)) : SplitAt m x ps ls e := by
  obtain ⟨T,g,u,t,b⟩ := h.split
  exact ⟨T,g,u,b,fun a => Or.inr (t a)⟩

theorem record_graph (h : Available k Γ x) (t : ∀ e, SplitAt m x ps ls e) :
    ∃ B : Diagram X, Diagram.Input k Γ ps ls B ∧ B.scalar = closedValue x ∧
      Diagram.Growth 2 (unlabelled (R := R) c x) B ∧ Recording (R := R) k Γ c x B := by
  unfold SplitAt at t
  choose d l r n f using t
  let D := unlabelled (R := R) c x
  refine ⟨D.divide d,⟨expand_available d H l h,?_⟩,expand_value d H l c x,
    Diagram.divide_growth (D := D) d n,⟨d,l,r,n,rfl⟩⟩
  rintro ⟨e,j⟩
  rcases f e j with ⟨g,u⟩|g
  · refine Or.inl ⟨g,?_⟩
    rintro i ⟨v,a⟩ b
    exact Refinement.split_return d m x r l i v (u i v (congrArg Sigma.fst b)) a
  exact Or.inr g

end Holant.Layout.Network.Faces
