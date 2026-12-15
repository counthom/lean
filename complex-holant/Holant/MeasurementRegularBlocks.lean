import Holant.Rectangular

/-!
# The square algebra behind the rectangular slices

The arbitrary rectangular blocks detect every input row. Once a slice
acts as a unit, the algebra appearing on that input is a product of
full matrix algebras with identity on the spectator indices.
-/

namespace Holant.Shape
open Matrix Classical
open scoped Kronecker
noncomputable section

variable {I : Type} (d : Shape)

theorem amplify_cancel {M N : Matrix d.right I ℂ}
    (h : ∀ X : d.Rect, d.amplify X * M = d.amplify X * N) : M = N := by
  ext ⟨x, i, v⟩ j
  let X : d.Rect := Pi.single x (Matrix.of fun _ s => if s = i then 1 else 0)
  have he := congrArg (fun A => A ⟨x, d.u₀ x, v⟩ j) (h X)
  have hh (A : Matrix d.right I ℂ) :
      (d.amplify X * A) ⟨x, d.u₀ x, v⟩ j = A ⟨x, i, v⟩ j := by
    have hu := d.amplified_row X Aᵀ j x (d.u₀ x) v
    simpa [X] using hu
  exact (hh M).symm.trans (he.trans (hh N))

abbrev RightAlgebra := ∀ x : d.X, Sq (d.S x)

def squareBlock (X : d.RightAlgebra) : Sq d.right :=
  blockDiagonal' fun i => X i ⊗ₖ (1 : Sq (d.V i))

theorem squareBlock_one : d.squareBlock 1 = 1 := by
  simp only [squareBlock, Pi.one_apply, one_kronecker_one]
  exact blockDiagonal'_one

theorem squareBlock_mul (X Y : d.RightAlgebra) :
    d.squareBlock (X * Y) = d.squareBlock X * d.squareBlock Y := by
  rw [squareBlock, squareBlock, squareBlock, ← blockDiagonal'_mul]
  simp only [Pi.mul_apply, ← mul_kronecker_mul, Matrix.mul_one]

theorem squareBlock_adjoint (X : d.RightAlgebra) :
    d.squareBlock (fun x => (X x)ᴴ) = (d.squareBlock X)ᴴ := by
  simp only [squareBlock, blockDiagonal'_conjTranspose, conjTranspose_kronecker, conjTranspose_one]

theorem squareBlock_injective : Function.Injective d.squareBlock := by
  intro X Y he
  funext x
  ext i j
  have hh := congrArg (fun M => M ⟨x, i, d.v₀ x⟩ ⟨x, j, d.v₀ x⟩) he
  simpa [squareBlock] using hh

theorem return_amplify (X : d.Back) (Y : d.Rect) :
    d.returnBlock X * d.amplify Y = d.squareBlock (fun x => X x * Y x) := by
  rw [returnBlock, amplify, squareBlock, ← blockDiagonal'_mul]
  simp only [← mul_kronecker_mul, Matrix.mul_one]

theorem amplify_squareBlock (X : d.Rect) (Y : d.RightAlgebra) :
    d.amplify X * d.squareBlock Y = d.amplify (fun x => X x * Y x) := by
  rw [amplify, squareBlock, amplify, ← blockDiagonal'_mul]
  simp only [← mul_kronecker_mul, Matrix.mul_one]

variable (U : Matrix I d.right ℂ)

def represented : d.RightAlgebra →ₗ[ℂ] Sq I where
  toFun X := U * d.squareBlock X * Uᴴ
  map_add' X Y := by
    have he : d.squareBlock (X + Y) = d.squareBlock X + d.squareBlock Y := by
      simp only [squareBlock, Pi.add_apply, add_kronecker]
      exact blockDiagonal'_add _ _
    rw [he, Matrix.mul_add, Matrix.add_mul]
  map_smul' z X := by
    have he : d.squareBlock (z • X) = z • d.squareBlock X := by
      simp only [squareBlock, Pi.smul_apply, smul_kronecker]
      exact blockDiagonal'_smul z (fun i => X i ⊗ₖ (1 : Sq (d.V i)))
    rw [he, Matrix.mul_smul, Matrix.smul_mul]
    rfl

theorem represented_apply (X : d.RightAlgebra) :
    d.represented U X = U * d.squareBlock X * Uᴴ := rfl

theorem represented_adjoint (X : d.RightAlgebra) :
    d.represented U (fun x => (X x)ᴴ) = (d.represented U X)ᴴ := by
  rw [represented_apply, represented_apply, squareBlock_adjoint, conjTranspose_mul,
    conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

variable [Fintype I] {U : Matrix I d.right ℂ} (hu : Frame U)
include hu

theorem represented_mul (X Y : d.RightAlgebra) :
    d.represented U (X * Y) = d.represented U X * d.represented U Y := by
  rw [represented_apply, represented_apply, represented_apply, squareBlock_mul,
    ← Matrix.mul_assoc (U * _ * Uᴴ), ← Matrix.mul_assoc (U * _ * Uᴴ),
    Matrix.mul_assoc (U * _) Uᴴ, hu.eq, Matrix.mul_one]
  simp only [Matrix.mul_assoc]

theorem represented_injective : Function.Injective (d.represented U) := by
  have he (X : d.RightAlgebra) : Uᴴ * d.represented U X * U = d.squareBlock X := by
    rw [represented_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hu.eq, Matrix.one_mul,
      Matrix.mul_assoc, hu.eq, Matrix.mul_one]
  intro X Y hx
  apply d.squareBlock_injective
  rw [← he X, ← he Y, hx]

end
end Holant.Shape
