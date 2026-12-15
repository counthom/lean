import Holant.InstanceFormula

/-!
# Unrestricted complex Holant on a finite signature set

The obstruction criterion and the uniform structural program are
combined with a calculation for every ordinary unsigned input graph.
The policy, coefficient field, menu and finite code are independent
of the graph. The bound on a graph calculation counts operations on
one path and permits dependence on the number of input edges.

This is an algebraic statement. It makes no claim about the time to
construct certificates, evaluate a sum, or recover values modulo primes.
-/

open Matrix
noncomputable section
namespace Holant
open Classical Layout Layout.Compression Replica Tower

variable {I X E : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    [Fintype X] [Fintype E] {F : Finset (Signature I)} {k : Subfield ℂ}
    {Γ Δ : Menu} {ps qs : List Tower.Port} {ms : List LineType} {n m : ℕ}
open Measurement

/-- All the choices before the instance quantifier are common to the
entire signature set. Empty sets and nullary signatures are permitted. -/
def UniformEvaluation (k : Subfield ℂ) (F : Finset (Signature I)) : Prop :=
  ∃ (Γ : Menu) (qs ls : List Tower.Port) (N : ℕ) (_ : Nonempty (Index (2 * N)))
    (v : Index (2 * N) → Index (2 * N) ⊕ Index (2 * N) → ℤ)
    (P : Policy k Γ v (qs ++ ls)),
    Passage k (Signature.initial F) Γ ∧ Library k Γ (Fintype.card I) qs ∧
    qs.length ≤ libraryBound (domainPort I) ∧ ThinList k Γ ls ∧
    (∀ p ∈ qs ++ ls, p.size ≤ Fintype.card I) ∧
    0 < N ∧ Fintype.card (Index (2 * N) ⊕ Index (2 * N)) = 16 * N ∧
    IntegerRows (2 * N) v ∧
    ∀ {X E : Type} [Fintype X] [Fintype E] (H : Instance F X E),
      ∃ t : Instance.Tree P H, t.Formula

theorem Setup.evaluate [IsAlgClosed k] [ConjField k] (h : Setup k F) :
    UniformEvaluation k F := by
  obtain ⟨Γ,qs,ls,e,a,b,c,s,l⟩ := h
  obtain ⟨N,f,v,z,w,g,o⟩ := s.operations
  obtain ⟨P⟩ := o.policy
  refine ⟨Γ,qs,ls,N,f,v,P,e,a,b,c,s.sizes,z,w,g,?_⟩
  intro X E _ _ H
  obtain ⟨t⟩ := (l H).tree P (by simp)
  exact ⟨t,t.specification s.sizes⟩

def Classification (k : Subfield ℂ) (F : Finset (Signature I)) : Prop :=
  (¬Obstruction k (Signature.initial F) ↔ PositiveBlocks k (Signature.initial F)) ∧
  (¬Obstruction k (Signature.initial F) ↔ ThreeGroups k (Signature.initial F)) ∧
  (¬Obstruction k (Signature.initial F) → HasProgram k F ∧ UniformEvaluation k F)

theorem recursive_classification [IsAlgClosed k] [ConjField k] (F : Finset (Signature I))
    (hf : ∀ f ∈ F, ∀ i, f.value i ∈ k) : Classification k F := by
  obtain ⟨b,c,a⟩ := structural_classification F hf
  exact ⟨b,c,fun h => ⟨a h,(setup F hf h).evaluate⟩⟩

/-- Arbitrary complex entries and no free unary signatures. -/
theorem complex_holant (F : Finset (Signature I)) :
    Classification (Signature.coefficients F) F :=
  recursive_classification F (Signature.entries_mem F)

/-- Specialization to the algebraic numbers. -/
theorem algebraic_holant (F : Finset (Signature I)) (hf : ∀ f ∈ F, ∀ i, f.value i ∈ algNumbers) :
    Classification algNumbers F :=
  recursive_classification F hf

end Holant
