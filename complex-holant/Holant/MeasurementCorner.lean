import Holant.MeasurementGram

/-!
# Refine a corner by orthogonal projections

The inverse in the corner is computed on the ambient space by adjoining
the complementary projection once to the Gram sum. Every subcorner is
handled on this same ambient space and retains its full matrix span.
-/

namespace Holant.Measurement
open Matrix
noncomputable section

variable {I D : Type*} [Fintype D]

/-- Restriction to one self-adjoint block, retaining all original labels. -/
def restrictTo (P : Matrix D D ℂ) (M : I → Matrix D D ℂ) : I → Matrix D D ℂ :=
  fun i => P * M i * P

structure Corner (P : Matrix D D ℂ) (M : I → Matrix D D ℂ) : Prop extends Projection P where
  left : ∀ i, P * M i = M i
  right : ∀ i, M i * P = M i
  full : ∀ X, P * X * P ∈ Submodule.span ℂ (Set.range M)

variable {P A : Matrix D D ℂ} {M : I → Matrix D D ℂ}

theorem Projection.corner (h : Projection P)
    (hM : Submodule.span ℂ (Set.range M) = ⊤) : Corner P (restrictTo P M) where
  toProjection := h
  left i := by simp only [restrictTo, ← Matrix.mul_assoc, h.idem]
  right i := by simp only [restrictTo, Matrix.mul_assoc, h.idem]
  full X := by
    have hX : X ∈ Submodule.span ℂ (Set.range M) := by rw [hM]; exact Submodule.mem_top
    induction hX using Submodule.span_induction with
    | mem _ he =>
      obtain ⟨i, rfl⟩ := he
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero => simp
    | add x y _ _ hx hy =>
      rw [Matrix.mul_add, Matrix.add_mul]
      exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      rw [Matrix.mul_smul, Matrix.smul_mul]
      exact Submodule.smul_mem _ _ hx

theorem Projection.reverse_support (h : Projection P) (hA : Projection A) (he : A * P = A) :
    P * A = A := by
  simpa only [conjTranspose_mul, h.hermitian, hA.hermitian] using congrArg Matrix.conjTranspose he

omit [Fintype D] in
theorem span_adjoint {X : Matrix D D ℂ} (h : X ∈ Submodule.span ℂ (Set.range M)) :
    Xᴴ ∈ Submodule.span ℂ (Set.range fun i => (M i)ᴴ) := by
  induction h using Submodule.span_induction with
  | mem _ he =>
    obtain ⟨i, rfl⟩ := he
    exact Submodule.subset_span ⟨i, rfl⟩
  | zero => simp
  | add x y _ _ hx hy =>
    rw [conjTranspose_add]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [conjTranspose_smul]
    exact Submodule.smul_mem _ _ hx

namespace Corner
variable (h : Corner P M)
include h

theorem adjoint : Corner P (fun i => (M i)ᴴ) where
  toProjection := h.toProjection
  left i := by
    simpa only [conjTranspose_mul, h.hermitian] using congrArg Matrix.conjTranspose (h.right i)
  right i := by
    simpa only [conjTranspose_mul, h.hermitian] using congrArg Matrix.conjTranspose (h.left i)
  full X := by
    simpa only [conjTranspose_mul, h.hermitian, conjTranspose_conjTranspose,
      Matrix.mul_assoc] using span_adjoint (h.full Xᴴ)

theorem identity_mem : P ∈ Submodule.span ℂ (Set.range M) := by
  simpa only [h.idem] using h.full P

theorem product_left (i : I) : P * ((M i)ᴴ * M i) = (M i)ᴴ * M i := by
  rw [← Matrix.mul_assoc, h.adjoint.left]

theorem product_right (i : I) : (M i)ᴴ * M i * P = (M i)ᴴ * M i := by
  rw [Matrix.mul_assoc, h.right]

end Corner

variable [Fintype I] [DecidableEq D]

def gramSum (P : Matrix D D ℂ) (M : I → Matrix D D ℂ) : Matrix D D ℂ :=
  1 - P + ∑ i, (M i)ᴴ * M i

def normalizedProducts (P : Matrix D D ℂ) (M : I → Matrix D D ℂ) : I → Matrix D D ℂ :=
  fun i => (gramSum P M)⁻¹ * ((M i)ᴴ * M i)

def refinement (P : Matrix D D ℂ) (M : I → Matrix D D ℂ) : I → Matrix D D ℂ :=
  fun i => normalize (normalizedProducts P M i)

namespace Corner
variable (h : Corner P M)
include h

theorem gram_unit : IsUnit (gramSum P M) := by
  let F : Option I → Matrix D D ℂ
    | none => 1 - P
    | some i => (M i)ᴴ
  have hp : P ∈ Submodule.span ℂ (Set.range F) := by
    have hs : Set.range (fun i => (M i)ᴴ) ⊆ Set.range F := by
      rintro _ ⟨i, rfl⟩
      exact ⟨some i, rfl⟩
    exact Submodule.span_mono hs h.adjoint.identity_mem
  have ho : (1 : Matrix D D ℂ) ∈ Submodule.span ℂ (Set.range F) := by
    have hc : 1 - P ∈ Submodule.span ℂ (Set.range F) := Submodule.subset_span ⟨none, rfl⟩
    simpa only [sub_add_cancel] using Submodule.add_mem _ hc hp
  have he : Holant.Residual.gram F = gramSum P M := by
    rw [Holant.Residual.gram, Fintype.sum_option]
    simp only [gramSum, F, conjTranspose_sub, conjTranspose_one, h.hermitian,
      conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
      Matrix.one_mul, h.idem, sub_self, sub_zero]
  rw [← he]
  exact (Holant.Residual.jointRanges_of_one_mem_span ho).isUnit

theorem gram_self : (gramSum P M)ᴴ = gramSum P M := by
  simp only [gramSum, conjTranspose_add, conjTranspose_sub, conjTranspose_one, h.hermitian,
    conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose]

theorem gram_supported : gramSum P M * P = ∑ i, (M i)ᴴ * M i := by
  simp only [gramSum, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, h.idem, sub_self,
    zero_add, Matrix.sum_mul, h.product_right]

theorem commute_gram (ht : GramTest M) (i : I) :
    (M i)ᴴ * M i * (gramSum P M)⁻¹ = (gramSum P M)⁻¹ * ((M i)ᴴ * M i) := by
  have hc : (M i)ᴴ * M i * gramSum P M = gramSum P M * ((M i)ᴴ * M i) := by
    simp only [gramSum, Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, h.product_right, h.product_left]
    exact congrArg (_ + ·) (Commute.sum_right _ _ _ (fun j _ => ht.commute i j)).eq
  have hu := (isUnit_iff_isUnit_det _).mp h.gram_unit
  apply h.gram_unit.mul_right_inj.mp
  rw [mul_nonsing_inv_cancel_left _ _ hu, ← Matrix.mul_assoc, ← hc,
    mul_nonsing_inv_cancel_right _ _ hu]

theorem cover (ht : GramTest M) : Cover (normalizedProducts P M) P where
  selfadjoint i := by
    simp only [normalizedProducts, conjTranspose_mul, conjTranspose_nonsing_inv, h.gram_self,
      conjTranspose_conjTranspose, h.commute_gram ht]
  supported i := by rw [normalizedProducts, Matrix.mul_assoc, h.product_right]
  sum := by
    unfold normalizedProducts
    rw [← Matrix.mul_sum, ← h.gram_supported, nonsing_inv_mul_cancel_left _ _
      ((isUnit_iff_isUnit_det _).mp h.gram_unit)]
  split i j := by
    rcases ht.split i j with hz | ⟨c, hc⟩
    · left
      unfold normalizedProducts
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((M i)ᴴ * M i), h.commute_gram ht,
        Matrix.mul_assoc _ ((M i)ᴴ * M i), hz, Matrix.mul_zero, Matrix.mul_zero]
    · exact Or.inr ⟨c, by simp only [normalizedProducts, hc, Matrix.mul_smul]⟩

end Corner
end
end Holant.Measurement
