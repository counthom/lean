import Holant.InnerInverse

/-!
# A unital space of rectangular blocks is regular

We can avoid choosing quotient bases and proving that each pair of
dimensions agrees. In a rectangular block X choose a generalized inverse
Y. Sandwiched between the two unit blocks, Y has the original shape.
This produces an inner inverse inside the given family of operators.
-/
open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Holant
open Classical

variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]

theorem exists_inner (M : Matrix A B ℂ) : ∃ J, InnerInverse M J := by
  let h := isHermitian_conjTranspose_mul_self M
  have he : Mᴴ * M = diagIn h.eigenvectorUnitary (fun i => ↑(h.eigenvalues i)) :=
    h.spectral_theorem
  have ht := InnerInverse.diagIn h.eigenvectorUnitary (fun i => ↑(h.eigenvalues i))
  have hh : InnerInverse (Mᴴ * M) (diagIn h.eigenvectorUnitary
      (invMonoidWithZeroHom ∘ (fun i => ↑(h.eigenvalues i)))) := by
    exact (by rw [← he] at ht; exact ht)
  exact ⟨_,hh.of_gram⟩

/-- The participating spaces can have unused dimensions. We cancel
only the given inclusions and projections. -/
theorem inner_sandwich (U : Matrix I A ℂ) (V : Matrix B I ℂ)
    {X E : Matrix A B ℂ} {Y : Matrix B A ℂ} (h : InnerInverse X Y)
    (hinj : Function.Injective fun Z : Matrix A B ℂ => U * Z * V)
    (hl : (U * E * V) * (U * X * V) = U * X * V)
    (hr : (U * X * V) * (U * E * V) = U * X * V) :
    InnerInverse (U * X * V) (U * (E * Y * E) * V) := by
  have he : E * V * U * X = X := hinj (by simpa only [Matrix.mul_assoc] using hl)
  have hf : X * V * U * E = X := hinj (by simpa only [Matrix.mul_assoc] using hr)
  unfold InnerInverse
  calc _ = U * ((X * V * U * E) * Y * (E * V * U * X)) * V := by simp only [Matrix.mul_assoc]
       _ = _ := by rw [he,hf,h]

namespace Shape
variable (d : Shape)

/-- Arbitrary first-leg coefficients fill all rectangular blocks. -/
abbrev Rect := ∀ x : d.X, Matrix (d.U x) (d.S x) ℂ
abbrev Back := ∀ x : d.X, Matrix (d.S x) (d.U x) ℂ

def amplify (X : d.Rect) : Matrix d.aux d.right ℂ :=
  blockDiagonal' fun i => X i ⊗ₖ (1 : Sq (d.V i))

def returnBlock (Y : d.Back) : Matrix d.right d.aux ℂ :=
  blockDiagonal' fun i => Y i ⊗ₖ (1 : Sq (d.V i))

theorem amplifier_mul (X E : d.Rect) (Y : d.Back) :
    d.amplify X * d.returnBlock Y * d.amplify E =
      d.amplify (fun i => X i * Y i * E i) := by
  rw [amplify,amplify,returnBlock,← blockDiagonal'_mul,← blockDiagonal'_mul]
  simp only [← mul_kronecker_mul,Matrix.one_mul]
  rfl

theorem amplifier_inverse (X : d.Rect) : ∃ Y, InnerInverse (d.amplify X) (d.returnBlock Y) := by
  choose Y hY using fun i => exists_inner (X i)
  refine ⟨Y,?_⟩
  rw [InnerInverse,amplifier_mul]
  exact congrArg d.amplify (funext hY)

end Shape
end Holant
