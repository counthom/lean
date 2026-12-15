import Holant.MeasurementRegularBlocks

/-!
# A triangle with an orthogonal slice identity

On the second input support the entire slice algebra is exactly a
product of full matrix algebras with spectators in an orthogonal frame.
The left and right identity laws allow us to work with rectangular
matrix units throughout.
-/

namespace Holant
open Matrix Classical
noncomputable section

variable {A I : Type} [Fintype A] [Fintype I]

namespace PairData
variable (D : PairData A I) {W : Matrix I D.d.aux ℂ} (hw : Frame W) (e : A → ℂ)
include hw

theorem input_identity
    (hr : ∀ x, sliceOne (D.mat * Wᴴ) x * sliceOne (D.mat * Wᴴ) e = sliceOne (D.mat * Wᴴ) x) :
    D.Rᵀ * D.output W * D.d.amplify (D.firstBlocks e) = 1 := by
  apply D.d.amplify_cancel
  intro X
  obtain ⟨x, rfl⟩ := D.fill X
  apply D.cancel_factors hw
  simpa only [D.sliceOne_eq, Matrix.mul_one, Matrix.mul_assoc] using hr x

theorem input_frame (he : (sliceOne (D.mat * Wᴴ) e).IsHermitian)
    (hr : ∀ x, sliceOne (D.mat * Wᴴ) x * sliceOne (D.mat * Wᴴ) e = sliceOne (D.mat * Wᴴ) x) :
    D.output W * D.d.amplify (D.firstBlocks e) = D.R.map star := by
  have hh : D.Rᵀ * sliceOne (D.mat * Wᴴ) e = D.Rᵀ := by
    rw [D.sliceOne_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, D.input_identity hw e hr,
      Matrix.one_mul]
  have hg := congrArg Matrix.conjTranspose hh
  rw [conjTranspose_mul, he.eq, transpose_conjTranspose, D.sliceOne_eq, Matrix.mul_assoc,
    D.right_frame.rightInverse, Matrix.mul_one] at hg
  exact hg

theorem slice_as_block (hl : ∀ x,
      sliceOne (D.mat * Wᴴ) e * sliceOne (D.mat * Wᴴ) x = sliceOne (D.mat * Wᴴ) x)
    (X : D.d.Rect) (Y : D.d.Back)
    (hy : InnerInverse (D.d.amplify (D.firstBlocks e)) (D.d.returnBlock Y)) :
    D.d.amplify X = D.d.amplify (D.firstBlocks e) * D.d.squareBlock (fun b => Y b * X b) := by
  let E := D.d.amplify (D.firstBlocks e)
  have he : E * D.Rᵀ * D.output W * D.d.amplify X = D.d.amplify X := by
    obtain ⟨x, rfl⟩ := D.fill X
    apply D.cancel_factors hw
    simpa only [E, D.sliceOne_eq, Matrix.mul_assoc] using hl x
  rw [← D.d.return_amplify]
  change D.d.amplify X = E * (D.d.returnBlock Y * D.d.amplify X)
  calc
    _ = E * D.Rᵀ * D.output W * D.d.amplify X := he.symm
    _ = E * D.d.returnBlock Y * E * D.Rᵀ * D.output W * D.d.amplify X := by rw [hy]
    _ = E * (D.d.returnBlock Y * (E * D.Rᵀ * D.output W * D.d.amplify X)) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [he]

end PairData

theorem Triangle.slice_model {F : Matrix (A × I) I ℂ} (h : Triangle F) (e : A → ℂ)
    (he : (sliceOne F e).IsHermitian)
    (hl : ∀ x, sliceOne F e * sliceOne F x = sliceOne F x)
    (hr : ∀ x, sliceOne F x * sliceOne F e = sliceOne F x) :
    ∃ (d : Shape) (U : Matrix I d.right ℂ), Frame U ∧
      Set.range (sliceOne F) = Set.range (d.represented U) := by
  obtain ⟨D, W, hw, rfl⟩ := h
  have hu := D.input_frame hw e he hr
  have hh : (D.R.map star)ᴴ = D.Rᵀ := by ext; simp
  refine ⟨D.d, D.R.map star, D.right_frame.conjugate, Set.ext fun L => ?_⟩
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨Y, hy⟩ := D.d.amplifier_inverse (D.firstBlocks e)
    refine ⟨fun b => Y b * D.firstBlocks x b, ?_⟩
    rw [D.sliceOne_eq, D.slice_as_block hw e hl (D.firstBlocks x) Y hy,
      Shape.represented_apply, hh, ← Matrix.mul_assoc (D.output W), hu]
  · rintro ⟨X, rfl⟩
    obtain ⟨x, hx⟩ := D.fill (fun b => D.firstBlocks e b * X b)
    refine ⟨x, ?_⟩
    rw [D.sliceOne_eq, hx, ← Shape.amplify_squareBlock, ← Matrix.mul_assoc (D.output W),
      hu, Shape.represented_apply, hh]

end
end Holant
