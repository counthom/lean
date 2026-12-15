import Holant.UniformSigned
import Holant.ComplexHolant
import Holant.NamedCriteria
import Holant.FieldAgreement

/-!
# Unrestricted complex Holant on finite domains

The obstruction requires a finite derivation ending at a positive definite
gate of flattening rank greater than one. The two equivalent universal laws
also use final named outputs. On the side without that obstruction there are
two exact graph formulas. Uniform execution has depth independent of the graph.
Repeated compression uses the dimensions on the original input edges.

These statements are structural. No bound on computing the witnesses or
on the time for summing the terms is asserted.
-/

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Holant
open Classical

variable {A B C I : Type} {k : Subfield ℂ} {Γ Λ : Menu}
open Tower

theorem Menu.final_criteria_set {Δ : Menu} (g : ∀ t, t ∈ Γ ↔ t ∈ Δ) :
    (RankObstruction (Menu.coefficients Γ) Γ ↔ RankObstruction (Menu.coefficients Δ) Δ) ∧
    (FinalBlocks (Menu.coefficients Γ) Γ ↔ FinalBlocks (Menu.coefficients Δ) Δ) ∧
    (FinalTriangles (Menu.coefficients Γ) Γ ↔ FinalTriangles (Menu.coefficients Δ) Δ) := by
  simp only [rank_obstruction,final_blocks,final_triangles]
  exact Menu.criterion_set g

theorem signed_finite_domain_holant (Γ : Menu) :
    let k := Menu.coefficients Γ
    (¬RankObstruction k Γ ↔ FinalBlocks k Γ) ∧
    (¬RankObstruction k Γ ↔ FinalTriangles k Γ) ∧
    (¬RankObstruction k Γ → SignedUniformExecution k Γ ∧ SignedEvaluation k Γ) := by
  let k := Menu.coefficients Γ
  obtain ⟨b,t⟩ := final_criteria (k := k) Γ
  refine ⟨b,t,fun h => ?_⟩
  have v := mt rank_obstruction.mpr h
  exact ⟨(signed_uniform_holant Γ).2.2 v,((signed_holant Γ).2.2 v).2⟩

theorem algebraic_signed_finite_domain_holant (Γ : Menu) (h : Γ.over algNumbers) :
    (¬RankObstruction algNumbers Γ ↔ FinalBlocks algNumbers Γ) ∧
    (¬RankObstruction algNumbers Γ ↔ FinalTriangles algNumbers Γ) ∧
    (¬RankObstruction algNumbers Γ →
      SignedUniformExecution algNumbers Γ ∧ SignedEvaluation algNumbers Γ) := by
  rw [← Menu.coefficients_algebraic h]
  exact signed_finite_domain_holant Γ

variable [Fintype I] [Nonempty I] [DecidableEq I] (F : Finset (Signature I))

/-- The two equivalent structure laws and both formulas use one set of signatures. -/
theorem finite_domain_holant :
    let k := Signature.coefficients F
    let Γ := Signature.initial F
    (¬RankObstruction k Γ ↔ FinalBlocks k Γ) ∧
    (¬RankObstruction k Γ ↔ FinalTriangles k Γ) ∧
    (¬RankObstruction k Γ → UniformExecution k F ∧ UniformEvaluation k F) := by
  obtain ⟨b,t⟩ := final_criteria (k := Signature.coefficients F) (Signature.initial F)
  refine ⟨b,t,fun h => ?_⟩
  have v := mt rank_obstruction.mpr h
  exact ⟨(uniform_holant F).2.2 v,((complex_holant F).2.2 v).2⟩

theorem algebraic_finite_domain_holant (hf : ∀ f ∈ F, ∀ i, f.value i ∈ algNumbers) :
    let Γ := Signature.initial F
    (¬RankObstruction algNumbers Γ ↔ FinalBlocks algNumbers Γ) ∧
    (¬RankObstruction algNumbers Γ ↔ FinalTriangles algNumbers Γ) ∧
    (¬RankObstruction algNumbers Γ → UniformExecution algNumbers F ∧ UniformEvaluation algNumbers F) := by
  rw [← Signature.coefficients_algebraic F hf]
  exact finite_domain_holant F

end Holant
