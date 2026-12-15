import Holant.PhaseSheets

/-! # On the opposite strand the transpose exchanges inclusion and restriction -/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Measurement.Closing
open Classical Residual

variable {E M : Type} [Fintype E] [DecidableEq E] {V L : E → Type}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Fintype (L i)]
variable {B : E → Type}
    {D : ∀ i, B i → Type} [∀ i b, Fintype (D i b)] [∀ i b, DecidableEq (D i b)]
    (S : ∀ i, Corners (V i) (D i)) (b : ∀ i, B i)

omit [∀ i b, Fintype (D i b)] [DecidableEq E] [∀ i, DecidableEq (V i)] in
theorem double_put : place (fun i => (S i).matrixSpace) b =
    (place S b ⊗ₖ (takeOut S b)ᵀ).submatrix (bySide V) (bySide (subspace D b)) := by
  ext x y
  simp only [place,takeOut,across,of_apply,Corners.matrixSpace,kroneckerMap_apply,
    transpose_apply,Matrix.submatrix_apply,Finset.prod_mul_distrib]
  rfl

omit [∀ i b, Fintype (D i b)] [DecidableEq E] [∀ i, DecidableEq (V i)] in
theorem double_read : takeOut (fun i => (S i).matrixSpace) b =
    (takeOut S b ⊗ₖ (place S b)ᵀ).submatrix (bySide (subspace D b)) (bySide V) := by
  ext x y
  simp only [place,takeOut,across,of_apply,Corners.matrixSpace,kroneckerMap_apply,
    transpose_apply,Matrix.submatrix_apply,Finset.prod_mul_distrib]
  rfl

omit [∀ i b, Fintype (D i b)] [∀ i, DecidableEq (V i)] in
theorem restrict_auxiliary (T A : Open V) :
    restrict (fun i => (S i).matrixSpace) b (auxiliary T A) =
      auxiliary (restrict S b T) ((place S b)ᵀ * A * (takeOut S b)ᵀ) := by
  rw [restrict,double_read,double_put,auxiliary,submatrix_mul_equiv,submatrix_mul_equiv,
    ← mul_kronecker_mul,← mul_kronecker_mul]
  rfl

def extendAux (A : Open (subspace D b)) : Open V := (takeOut S b)ᵀ * A * (place S b)ᵀ

omit [∀ i, DecidableEq (V i)] in
theorem auxiliary_on_sector (T : Open V) (A : Open (subspace D b)) :
    restrict (fun i => (S i).matrixSpace) b (auxiliary T (extendAux S b A)) =
      auxiliary (restrict S b T) A := by
  have he : (place S b)ᵀ * (takeOut S b)ᵀ = 1 := by rw [← transpose_mul,take_place,transpose_one]
  rw [restrict_auxiliary,extendAux,← Matrix.mul_assoc,← Matrix.mul_assoc,he,Matrix.one_mul,
    Matrix.mul_assoc,he,Matrix.mul_one]

end Holant.Measurement.Closing
