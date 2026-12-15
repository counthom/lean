import Holant.AxisPacking
import Holant.DoubleCone

/-!
# Grouped marginals in the original coordinates and the sector frames
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Layout
open Classical Replica Residual

variable {I A B C D Z : Type} [Fintype I] [DecidableEq I] {U W : I → Type}
  {w : ∀ i, Bundle (W i)} {a : Bundle A} {z : Bundle Z} {k : Subfield ℂ} {Γ : Menu}

theorem reindexed_frame [Fintype B] [Fintype C] (e : C ≃ B)
    {F : Matrix B A ℂ} (h : Frame F) : Frame (F.submatrix e id) := by
  unfold Frame
  rw [conjTranspose_submatrix,submatrix_mul_equiv,h.eq,submatrix_id_id]

theorem gram_in_frames [Fintype A] [Fintype B] [Fintype C] (E : Matrix D A ℂ)
    {F : Matrix B C ℂ} (h : Frame F) (X : Matrix A C ℂ) :
    (E * X * Fᵀ) * (E * X * Fᵀ)ᴴ = extendBy E (X * Xᴴ) := by
  have hh : Fᵀ * Fᵀᴴ = 1 := h.rightInverse
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ Fᵀ,hh,Matrix.mul_one,
    conjTranspose_mul]
  simp only [extendBy,Matrix.mul_assoc]

variable {i : I} {s : Finset I} (hi : i ∉ s)
  (p : Packing (fun j : s => w j.val))
  (q : Packing (fun j : {l // l ∉ insert i s} => w j.val))

def array (f : Matrix A (∀ j, W j) ℂ) : Matrix (A × W i × p.ι) q.ι ℂ :=
  of fun r u => slotCut f hi (r.1,r.2.1,p.place.symm r.2.2) (q.place.symm u)

def state (f : Matrix A (∀ j, W j) ℂ) := array hi p q f * (array hi p q f)ᴴ

variable [Fintype Z] {f : Z → Matrix A (∀ j, W j) ℂ}

theorem Rows.state_cone (h : Rows k Γ z a w f) (g : StableCones k Γ) (e : CopyCone k Γ z) :
    SliceMap k Γ z (a ⊙ₕ w i ⊙ₕ p.slots) (a ⊙ₕ w i ⊙ₕ p.slots)
      (fun t => state hi p q (f t)) := by
  have v : SliceMap k Γ z (a ⊙ₕ w i ⊙ₕ p.slots) q.slots.dual
      (fun t => array hi p q (f t)) := by
    unfold SliceMap
    rw [Bundle.dual_dual]
    exact h.split hi p q
  exact v.mul (v.adjoint e g) e

variable [Fintype B] [∀ i, Fintype (U i)]
  (E : Matrix A B ℂ) (L : ∀ i, Matrix (W i) (U i) ℂ)

theorem array_eq (v : Matrix B (∀ i, U i) ℂ) :
    array hi p q (E * v * (across L)ᵀ) =
      (E ⊗ₖ (L i ⊗ₖ (part L s).submatrix p.place.symm id)) * slotCut v hi *
        ((remain L (insert i s)).submatrix q.place.symm id)ᵀ := by
  ext ⟨a,b,t⟩ r
  rw [array,of_apply,cut_frame L E v hi]
  simp only [mul_apply,kroneckerMap_apply,transpose_apply,submatrix_apply,id_eq]

variable [∀ i, Fintype (W i)] [∀ i, DecidableEq (U i)]

omit [Fintype I] [∀ i, Fintype (U i)] in
theorem sub_frame (h : ∀ i, Frame (L i)) : Frame ((part L s).submatrix p.place.symm id) :=
  reindexed_frame _ (across_frame (L := fun j : s => L j.val) (fun j => h j.val))

theorem state_eq (v : Matrix B (∀ i, U i) ℂ) (h : ∀ i, Frame (L i)) :
    state hi p q (E * v * (across L)ᵀ) =
      inFrames E (L i ⊗ₖ (part L s).submatrix p.place.symm id) (grouped v hi) := by
  have hf : Frame ((remain L (insert i s)).submatrix q.place.symm id) :=
    reindexed_frame _ (across_frame (L := fun j : {l // l ∉ insert i s} => L j.val)
      (fun j => h j.val))
  rw [state,array_eq hi p q E L,gram_in_frames _ hf]
  rfl

end Holant.Layout
