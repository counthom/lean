import Holant.Instance

/-!
# One compression system and one program for every instance of the set

The atlas can be chosen even in the presence of the obstruction.
Absence of the obstruction supplies a finite program on its output
types. The length bound here uses that finite list with multiplicities.
-/

open Matrix
noncomputable section
namespace Holant
open Classical Layout Layout.Compression Replica

variable {I X E : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    [Fintype X] [Fintype E] {F : Finset (Signature I)} {k : Subfield ℂ}

variable {Δ : Menu} {ps : List Tower.Port}

theorem Instance.initialized (H : Instance F X E)
    (a : Tower.Atlas k (Signature.initial F) Δ (domainPort I) ps) :
    Initialized k Δ ps H.state :=
  compress_graph H.closed H.available H.live a.extension (fun _ => a)

theorem Instance.compress (H : Instance F X E)
    (a : Tower.Atlas k (Signature.initial F) Δ (domainPort I) ps) :
    H.value = 0 ∨ ∃ V : E → Tower.Port, (∀ e, V e ∈ ps) ∧
      ∃ z : State V H.ports, Available k Δ z ∧ Network.FullCuts z ∧ closedValue z = H.value := by
  rw [← H.value_eq]
  exact (H.initialized a).full_value H.closed

def InitialProgram (k : Subfield ℂ) (F : Finset (Signature I)) :=
  ∃ (Δ : Menu) (ps : List Tower.Port), Tower.Atlas k (Signature.initial F) Δ (domainPort I) ps ∧
    (∃ d ≤ Tower.weight ps, Nonempty (Tower.Program k Δ ps [] d)) ∧
    ∀ {X E : Type} [Fintype X] [Fintype E] (H : Instance F X E), Initialized k Δ ps H.state

theorem initial_program (F : Finset (Signature I)) [IsAlgClosed k] [ConjField k]
    (hf : ∀ f ∈ F, ∀ i, f.value i ∈ k)
    (h : ¬ Obstruction k (Signature.initial F)) : InitialProgram k F := by
  obtain ⟨Δ,ps,a⟩ := Tower.input_charts (Signature.initial_over hf) (domainPort I)
  obtain ⟨d,r⟩ := Tower.compile ps [] a.extension.over
    ((no_obstruction.mp h).later a.extension.reach) a.ready (by simp [Tower.AvailableLines])
  exact ⟨Δ,ps,a,⟨d,r.some.depth,r⟩,fun H => H.initialized a⟩

/-- Structural classification with uniform compression of the original
unsigned input graphs, including empty graphs and nullary signatures. -/
theorem complex_inputs (F : Finset (Signature I)) :
    let k := Signature.coefficients F
    (¬Obstruction k (Signature.initial F) ↔ PositiveBlocks k (Signature.initial F)) ∧
    (¬Obstruction k (Signature.initial F) ↔ ThreeGroups k (Signature.initial F)) ∧
    (¬Obstruction k (Signature.initial F) → InitialProgram k F) :=
  ⟨(complex_signatures F).1,(complex_signatures F).2.1,initial_program F (Signature.entries_mem F)⟩

end Holant
