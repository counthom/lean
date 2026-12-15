import Holant.LibraryActions

/-! # The finite list with all its physical outputs, before any input graph -/

open Matrix
noncomputable section
namespace Holant
open Classical Layout Layout.Compression Replica Tower

variable {I X E : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    [Fintype X] [Fintype E] {F : Finset (Signature I)} {k : Subfield ℂ}
    {Γ Δ : Menu} {ps qs : List Tower.Port} {ms : List LineType} {n m : ℕ}

def Setup (k : Subfield ℂ) (F : Finset (Signature I)) : Prop :=
  ∃ (Γ : Menu) (qs ls : List Tower.Port), Passage k (Signature.initial F) Γ ∧
    Library k Γ (Fintype.card I) qs ∧ qs.length ≤ libraryBound (domainPort I) ∧
    ThinList k Γ ls ∧ Equipped k Γ (Fintype.card I) (qs ++ ls) ∧
    ∀ {X E : Type} [Fintype X] [Fintype E] (H : Instance F X E), H.Start k Γ qs

theorem setup [IsAlgClosed k] [ConjField k] (F : Finset (Signature I))
    (hf : ∀ f ∈ F, ∀ i, f.value i ∈ k)
    (h : ¬ Obstruction k (Signature.initial F)) : Setup k F := by
  obtain ⟨Γ,ps,qs,e,a,s,t,l⟩ := library (Signature.initial_over hf)
    (no_obstruction.mp h) (domainPort I)
  obtain ⟨Δ,ls,u,g,b⟩ := t.install (Fintype.card_pos (α := I))
  have w : Passage k Γ Δ := .enlarge u
  exact ⟨Δ,qs,ls,e.trans w,t.keep u,l,g,b,fun H => H.start (e.trans w) (a.later w) s⟩

theorem complex_setup (F : Finset (Signature I)) :
    let k := Signature.coefficients F
    (¬Obstruction k (Signature.initial F) ↔ PositiveBlocks k (Signature.initial F)) ∧
    (¬Obstruction k (Signature.initial F) ↔ ThreeGroups k (Signature.initial F)) ∧
    (¬Obstruction k (Signature.initial F) → Setup k F) :=
  ⟨(complex_inputs F).1,(complex_inputs F).2.1,setup F (Signature.entries_mem F)⟩

end Holant
