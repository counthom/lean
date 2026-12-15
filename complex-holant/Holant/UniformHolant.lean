import Holant.UniformInstance

/-! # One finite evaluation program per finite set of complex signatures -/

open Matrix
noncomputable section
namespace Holant
open Classical Layout Layout.Compression Replica Tower
variable {I X E : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    [Fintype X] [Fintype E] {F : Finset (Signature I)} {k : Subfield ℂ}
    {Γ Δ : Menu} {ps : List Tower.Port} {d : ℕ}

def UniformExecution (k : Subfield ℂ) (F : Finset (Signature I)) : Prop :=
  ∃ (Γ : Menu) (ps : List Tower.Port) (d : ℕ) (p : UniformProgram k Γ ps [] d),
    Passage k (Signature.initial F) Γ ∧
    FutureAtlas k Γ (domainPort I) ps ∧ ClosedPorts k Γ ps ∧
    ps.length ≤ chartBound (domainPort I) ∧ d ≤ Tower.weight ps ∧
    Tower.weight ps ≤ depthBound (Fintype.card I) ∧
    Passage k Γ p.finish ∧ NoQ k p.finish ∧
    ∀ {X E : Type} [Fintype X] [Fintype E] (H : Instance F X E), H.Uniform p

theorem uniform_execution [IsAlgClosed k] [ConjField k] (F : Finset (Signature I))
    (hf : ∀ f ∈ F, ∀ i, f.value i ∈ k)
    (h : ¬ Obstruction k (Signature.initial F)) : UniformExecution k F := by
  obtain ⟨Γ,ps,e,a,b,c⟩ := future_atlas (Signature.initial_over hf) (domainPort I)
  obtain ⟨d,⟨p⟩⟩ := UniformProgram.compile ps [] e.reach.over
    ((no_obstruction.mp h).later e.reach) a.ready (by simp [AvailableLines])
  exact ⟨Γ,ps,d,p,e,a,a.closed,b,p.depth,
    c,
    p.passage.1,p.passage.2,fun H => H.uniform e a p⟩

theorem uniform_holant (F : Finset (Signature I)) :
    let k := Signature.coefficients F
    (¬Obstruction k (Signature.initial F) ↔ PositiveBlocks k (Signature.initial F)) ∧
    (¬Obstruction k (Signature.initial F) ↔ ThreeGroups k (Signature.initial F)) ∧
    (¬Obstruction k (Signature.initial F) → UniformExecution k F) :=
  ⟨(complex_inputs F).1,(complex_inputs F).2.1,uniform_execution F (Signature.entries_mem F)⟩

end Holant
