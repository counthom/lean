import Holant.SignatureField

/-!
# Structural alternative for unrestricted complex signature sets

For the intrinsic field of each finite signature set, a positive
definite obstruction is the exact alternative to the singular block
and three-group laws. In its absence one finite tree controls every
occurrence of every input signature. No complexity classes occur here.
-/

open Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Holant
open Classical Tower

def Obstruction (k : Subfield ℂ) (Λ : Menu) : Prop :=
  ∃ (Γ : Menu), Reach k Λ Γ ∧ ∃ (A B : Type) (a : Bundle A) (b : Bundle B)
    (H : Sq (A × B)), Has k Γ (a ⊙ₕ b) H ∧ H.PosDef ∧
      ¬Factors (A := A) (B := B) (R := ℂ) H

theorem no_obstruction {k : Subfield ℂ} {Λ : Menu} : ¬ Obstruction k Λ ↔ NoQ k Λ := by
  constructor
  · intro hn Γ e A B a b H hd hp
    by_contra ht
    exact hn ⟨Γ,e,A,B,a,b,H,hd,hp,ht⟩
  rintro h ⟨Γ,e,A,B,a,b,H,hd,hp,ht⟩
  exact ht (h e a b H hd hp)

variable {I : Type} [Fintype I] [Nonempty I] [DecidableEq I] {k : Subfield ℂ}
    (F : Finset (Signature I))

def inputPorts : List Port :=
  if ∀ f ∈ F, f.arity = 0 then [] else [port (Bundle.atom I 0 true)]

theorem input_ready : Ready k (Signature.initial F) (inputPorts F) := by
  unfold inputPorts
  split
  · simp [Ready]
  next h =>
    push Not at h
    obtain ⟨f,h,e⟩ := h
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact Draw.wire 0 true (input_used F h e)

def HasProgram (k : Subfield ℂ) (F : Finset (Signature I)) : Prop :=
  ∃ d ≤ Tower.Diagram.units (Fintype.card I), Nonempty (Program k (Signature.initial F) (inputPorts F) [] d)

theorem program_signatures [IsAlgClosed k] [ConjField k] (hf : ∀ f ∈ F, ∀ i, f.value i ∈ k)
    (hq : NoQ k (Signature.initial F)) : HasProgram k F := by
  obtain ⟨d,w⟩ := Tower.compile _ [] (Signature.initial_over hf) hq (input_ready F)
    (by simp [AvailableLines])
  have he : Tower.weight (inputPorts F) ≤ Tower.Diagram.units (Fintype.card I) := by
    unfold inputPorts
    split
    · exact Nat.zero_le _
    exact le_rfl
  exact ⟨d,w.some.depth.trans he,w⟩

/-- The common theorem for any allowed coefficient field. -/
theorem structural_classification [IsAlgClosed k] [ConjField k]
    (hf : ∀ f ∈ F, ∀ i, f.value i ∈ k) :
    (¬Obstruction k (Signature.initial F) ↔ PositiveBlocks k (Signature.initial F)) ∧
    (¬Obstruction k (Signature.initial F) ↔ ThreeGroups k (Signature.initial F)) ∧
    (¬Obstruction k (Signature.initial F) → HasProgram k F) :=
  ⟨no_obstruction.trans noQ_iff_blocks,no_obstruction.trans noQ_iff_threeGroups,
    fun h => program_signatures F hf (no_obstruction.mp h)⟩

/-- Arbitrary complex entries with the relative algebraic closure of
the input field. The initial list includes no free unary signatures. -/
theorem complex_signatures :
    let k := Signature.coefficients F
    (¬Obstruction k (Signature.initial F) ↔ PositiveBlocks k (Signature.initial F)) ∧
    (¬Obstruction k (Signature.initial F) ↔ ThreeGroups k (Signature.initial F)) ∧
    (¬Obstruction k (Signature.initial F) → HasProgram k F) :=
  structural_classification F (Signature.entries_mem F)

/-- The algebraic-number form uses the fixed field of algebraic numbers. -/
theorem algebraic_signatures (hf : ∀ f ∈ F, ∀ i, f.value i ∈ algNumbers) :
    (¬Obstruction algNumbers (Signature.initial F) ↔ PositiveBlocks algNumbers (Signature.initial F)) ∧
    (¬Obstruction algNumbers (Signature.initial F) ↔ ThreeGroups algNumbers (Signature.initial F)) ∧
    (¬Obstruction algNumbers (Signature.initial F) → HasProgram algNumbers F) :=
  structural_classification F hf

end Holant
