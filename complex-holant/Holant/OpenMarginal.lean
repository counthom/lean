import Holant.OpenProduct

/-! # The marginal of a particular slot in the open product -/

open Matrix
noncomputable section
namespace Holant.Layout.OpenProduct
open Classical Replica Residual Strand
variable {I : Type} [Fintype I] [DecidableEq I] {U : I → Type} [∀ i, Fintype (U i)]

theorem reindex {A B : Type} [Fintype A] [Fintype B] (f : A ≃ B) (v w : B → ℂ) :
    star (v ∘ f) ⬝ᵥ (w ∘ f) = star v ⬝ᵥ w :=
  f.sum_comp (fun j => star (v j) * w j)

variable {J : I → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    {V : ∀ i, J i → Type} [∀ i j, Fintype (V i j)] [∀ i j, DecidableEq (V i j)]

def joint (v : ∀ i, block V i → ℂ) := tensor v ∘ collect V

theorem marginal (v : ∀ i, block V i → ℂ) (n : ∀ i, star (v i) ⬝ᵥ v i = 1)
    (i : I) (j : J i) :
    slotGram (joint v) ⟨i,j⟩ = slotGram (v i) j := by
  have e : joint v ∘ (collect V).symm = tensor v := rfl
  have h (M : Sq (V i j)) :
      (M * slotGram (joint v) ⟨i,j⟩).trace = (M * slotGram (v i) j).trace := by
    rw [← axis_trace (joint v) ⟨i,j⟩ M,← axis_trace (v i) j M,← reindex (collect V).symm,← group_axis,e,inner_axis _ n]
  ext a b
  simpa only [trace_single_mul,one_smul] using h (Matrix.single b a 1)

end Holant.Layout.OpenProduct
