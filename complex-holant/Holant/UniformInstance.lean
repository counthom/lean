import Holant.UniformEstimates
import Holant.UniformEntry

/-! # The whole program on an unsigned instance, including deficient input cuts -/

open Matrix
noncomputable section
namespace Holant
open Classical Layout Layout.Compression Replica Tower
variable {I X E : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    [Fintype X] [Fintype E] {F : Finset (Signature I)} {k : Subfield ℂ}
    {Γ Δ : Menu} {ps : List Tower.Port} {d : ℕ}

def Signature.arityBound (F : Finset (Signature I)) := F.sup Signature.arity

namespace Instance
variable (H : Instance F X E)

theorem degree_bound (i : X) :
    (H.diagram H.state).arity i ≤ Signature.arityBound F := by
  change Fintype.card (Fin (H.label i).val.arity) ≤ _
  rw [Fintype.card_fin]
  exact Finset.le_sup (f := Signature.arity) (H.label i).property

def Uniform (p : UniformProgram k Γ ps [] d) : Prop :=
  ∃ u : Diagram.Expansion k p.finish X,
    p.Computes (H.diagram H.state) (Signature.arityBound F) u ∧
    u.traceSum = H.value ∧
    u.Estimates p.peak d (Fintype.card E) ∧
    u.Shape (2 ^ d * Fintype.card E) (p.degree (Signature.arityBound F))

theorem uniform [IsAlgClosed k] [ConjField k] (e : Passage k (Signature.initial F) Γ)
    (a : FutureAtlas k Γ (domainPort I) ps) (p : UniformProgram k Γ ps [] d) :
    H.Uniform p := by
  let D := H.diagram H.state
  have l (i : D.E) : Live Γ (D.W i).wire :=
    (live_draw (e.identity (H.live i).identity)).left
  have g : Passage k Γ Γ := .enlarge (.start e.reach.over)
  obtain ⟨u,h⟩ := p.start e D H.available l (f := fun _ => ps)
    (fun _ => List.Subset.refl _) (fun _ => a.future g) H.degree_bound
  exact ⟨u,h,h.correct.trans H.value_eq,h.estimates,h.shape⟩

end Instance
end Holant
