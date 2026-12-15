import Holant.SingleTests

/-! # Images of a doubled conditional marginal -/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Residual
open Classical

variable {A B C U V W : Type} [Fintype B] [Fintype C]
  [Fintype U] [Fintype V] [Fintype W]
  {E : Matrix A U ℂ} {F : Matrix B V ℂ} {G : Matrix C W ℂ}

theorem partial_frame (f : Frame F) (E : Matrix A U ℂ) (H : Sq (U × V)) :
    partialLeft (inFrames E F H) = extendBy E (partialLeft H) := by
  have he : (onMatrices F)ᵀ = sandwich Fᵀ := rfl
  rw [partialLeft_act,partialLeft_act,doubled_frames,he,act_mul,act_mul,
    act_sandwich,Matrix.mul_one,show Fᵀ*Fᵀᴴ = 1 from f.rightInverse]
  exact act_sandwich _ _

omit [Fintype B] [Fintype C] in
theorem triple_frame (E : Matrix A U ℂ) (F : Matrix B V ℂ) (G : Matrix C W ℂ)
    (H : Sq (U × V × W)) :
    doubleTriple (inFrames E (F ⊗ₖ G) H) =
      (sandwich E ⊗ₖ sandwich F) * doubleTriple H * (sandwich G)ᵀ := by
  ext ⟨⟨a,u⟩,b,v⟩ ⟨c,w⟩
  change doubled (inFrames _ _ _) (a,u) ((b,c),(v,w)) = _
  rw [doubled_frames]
  let e : (((V × W) × (V × W)) × (U × U)) ≃ ((W × W) × ((U × U) × (V × V))) :=
    { toFun := fun p => ((p.1.1.2,p.1.2.2),p.2,(p.1.1.1,p.1.2.1))
      invFun := fun p => (((p.2.2.1,p.1.1),(p.2.2.2,p.1.2)),p.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simp only [mul_apply,Finset.sum_mul,← Fintype.sum_prod_type']
  apply Fintype.sum_equiv e
  intro p
  simp only [e,Equiv.coe_fn_mk,transpose_apply,doubleTriple,of_apply,kroneckerMap_apply,doubled,
    onMatrices,sandwich,map_apply,conjTranspose_apply,star_mul]
  ring

def doubleState (H : Sq (A × B × C)) := doubleTriple H * (doubleTriple H)ᴴ

theorem double_partial (H : Sq (A × B × C)) :
    partialLeft (doubleState H) = doubled H * (doubled H)ᴴ := by
  rw [← first_gram]
  ext i j
  simp [partialLeft,doubleState,firstMode,mul_apply,Fintype.sum_prod_type]

omit [Fintype B] in
theorem double_in_frames (E : Matrix A U ℂ) (F : Matrix B V ℂ) (g : Frame G)
    (H : Sq (U × V × W)) : doubleState (inFrames E (F ⊗ₖ G) H) =
      inFrames (sandwich E) (sandwich F) (doubleState H) := by
  have he : (sandwich G)ᵀ * (sandwich G)ᵀᴴ = 1 := g.sandwich_frame.rightInverse
  rw [doubleState,triple_frame,conjTranspose_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (sandwich G)ᵀ,he,Matrix.mul_one,conjTranspose_mul]
  simp only [inFrames,doubleState,Matrix.mul_assoc]

end Holant.Residual
