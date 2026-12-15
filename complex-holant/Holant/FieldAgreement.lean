import Holant.MenuSets
import Mathlib.Analysis.Complex.IsIntegral

/-! # For algebraic input the coefficient field is exactly the algebraic numbers -/

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Holant
open Classical

variable {A B C I : Type} {k : Subfield ℂ} {Γ Λ : Menu}

theorem relativeField_algebraic (h : k ≤ algNumbers) : relativeField k = algNumbers := by
  let L : IntermediateField ℚ ℂ :=
    k.toIntermediateField fun x => by simp
  have g : Algebra.IsAlgebraic ℚ L := (le_algebraicClosure_iff ℚ ℂ L).mp h
  exact congrArg IntermediateField.toSubfield
    (algebraicClosure.eq_restrictScalars_of_isAlgebraic ℚ L ℂ).symm

theorem Menu.coefficients_algebraic (h : Γ.over algNumbers) :
    Menu.coefficients Γ = algNumbers := by
  apply relativeField_algebraic
  refine sInf_le ⟨h,?_,inferInstance⟩
  exact mem_algebraicClosure_iff'.mpr (Complex.isIntegral_I ℚ)

theorem Signature.coefficients_algebraic [Finite I] [Nonempty I] (F : Finset (Signature I))
    (hf : ∀ f ∈ F, ∀ i, f.value i ∈ algNumbers) :
    Signature.coefficients F = algNumbers := by
  rw [← Signature.coefficients_initial]
  exact Menu.coefficients_algebraic (Signature.initial_over hf)

end Holant
