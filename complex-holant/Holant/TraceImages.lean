import Holant.DoubledImage

/-! # Partial traces inside a rectangular frame -/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Residual
open Classical

variable {A B C D U V W X : Type} [Fintype U] [Fintype V] [Fintype W] [Fintype X]

theorem reindex_extend (E : Matrix A U ℂ) (M : Sq U) (p : D → A) (q : X ≃ U) :
    (extendBy E M).submatrix p p =
      extendBy (E.submatrix p q) (M.submatrix q q) := by
  rw [extendBy,extendBy,conjTranspose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv]

variable [Fintype B] [Fintype C]
  {E : Matrix A U ℂ} {F : Matrix B V ℂ} {G : Matrix C W ℂ}

omit [Fintype B] in
theorem right_image (E : Matrix A U ℂ) (F : Matrix B V ℂ) (g : Frame G)
    (H : Sq (U × V × W)) :
    dropRight (inFrames E (F ⊗ₖ G) H) = inFrames E F (dropRight H) := by
  let p := Equiv.prodAssoc A B C
  let q := Equiv.prodAssoc U V W
  have he : (E ⊗ₖ (F ⊗ₖ G)).submatrix p q = ((E ⊗ₖ F) ⊗ₖ G) := by
    ext ⟨⟨a,b⟩,c⟩ ⟨⟨u,v⟩,w⟩
    exact (mul_assoc _ _ _).symm
  change partialLeft ((extendBy _ H).submatrix p p) = _
  rw [reindex_extend _ _ p q,he]
  exact partial_frame g (E ⊗ₖ F) (H.submatrix q q)

def associateMiddle (A B C : Type) : (A × C) × B ≃ A × B × C :=
  (Equiv.prodAssoc A C B).trans ((Equiv.refl A).prodCongr (Equiv.prodComm _ _))

omit [Fintype C] in
theorem middle_image (E : Matrix A U ℂ) (f : Frame F) (G : Matrix C W ℂ)
    (H : Sq (U × V × W)) :
    dropMiddle (inFrames E (F ⊗ₖ G) H) = inFrames E G (dropMiddle H) := by
  let p := associateMiddle A B C
  let q := associateMiddle U V W
  have he : (E ⊗ₖ (F ⊗ₖ G)).submatrix p q = ((E ⊗ₖ G) ⊗ₖ F) := by
    ext ⟨⟨a,c⟩,b⟩ ⟨⟨u,w⟩,v⟩
    change E a u * (F b v * G c w) = E a u * G c w * F b v
    ring
  change partialLeft ((extendBy _ H).submatrix p p) = _
  rw [reindex_extend _ _ p q,he]
  exact partial_frame f (E ⊗ₖ G) (H.submatrix q q)

end Holant.Residual
