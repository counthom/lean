import Holant.RecordGraph

/-! # Splitting the measured lines leaves the restricted ports unchanged -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Compression Tower Measurement Strand
variable {Γ : Menu} {k : Subfield ℂ} {ls : List LineType} {ps : List Port} {C : Edge}
    {M U X : Type} [Fintype M] [Fintype U] [Fintype X] {A : M → Edge} {Q : U → Port}
    {G : X → Ports (M ⊕ U)}
abbrev oneSide (A : M → Edge) (Q : U → Port) := edges A (Compression.edges Q)
variable (m : LabelsFor k Γ (oneSide A Q) G) (x : State (physicalTypes (oneSide A Q)) G)

omit [Fintype M] [Fintype U] [Fintype X] in
theorem pin_address (A : M → Edge) (Q : U → Port) {e : M ⊕ U} {i : U} (h : e = .inr i)
    (b : Bool) (t : (oneSide A Q e).sectors.I) :
    (⟨keep (i,b),()⟩ : Addressed (oneSide A Q)) = ⟨(e,b),t⟩ := by
  subst e
  cases t
  rfl

theorem SplitAt.pin (i : U) (t : Q i ∈ ps ∨ Q i ∈ ls.map LineType.port)
    (a : Has k Γ (Q i).wire 1)
    (r : ∀ j : U × Bool, FullAt (m.expose x) (keep j) ()) :
    SplitAt m x ps ls (.inr i) := by
  refine ⟨(Strand.unchanged (Q i)).map.system,unchanged_legal a,same_contains _,
    by change Fintype.card Unit ≤ 2; simp,?_⟩
  intro u
  rcases t with p|l
  · left
    refine ⟨p,?_⟩
    intro v j h s
    exact r (i,(G v).sign j) ⟨v,j⟩ s (pin_address A Q h _ s)
  exact Or.inr l

theorem record_sides (c : Compression.Closed G) (h : Available k Γ x)
    (t : ∀ i, Q i ∈ ps ∨ Q i ∈ ls.map LineType.port) (a : ∀ i, Has k Γ (Q i).wire 1)
    (l : ∀ i, Recorded k Γ ls (A i))
    (r : ∀ j : U × Bool, FullAt (m.expose x) (keep j) ()) :
    ∃ B : Diagram X, Diagram.Input k Γ ps ls B ∧ B.scalar = closedValue x ∧
      Diagram.Growth 2 (unlabelled (R := oneSide A Q) c x) B ∧
      Recording (R := oneSide A Q) k Γ c x B := by
  apply record_graph c m x h
  rintro (i|i)
  · exact SplitAt.line m x _ (l i)
  exact SplitAt.pin m x i (t i) (a i) r

end Holant.Layout.Network.Faces
