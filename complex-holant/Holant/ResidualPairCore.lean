import Holant.ResidualPairSupport

/-!
# One sector of a three-pair tensor

A single sector gives one pure pair and the two independent private
marginals. This is derived directly from the rectangular block model.
-/

namespace Holant
open Matrix Classical
open scoped Kronecker
noncomputable section

variable {A B D E F : Type}

namespace Residual

def pureCore (p : D → ℂ) (q : E → ℂ) (r : F → ℂ) :
    Matrix ((D × E) × (D × F)) (E × F) ℂ :=
  of fun i j => if i.1.1 = i.2.1 ∧ i.1.2 = j.1 ∧ i.2.2 = j.2
    then p i.1.1 * q j.1 * r j.2 else 0

def privateGram (q : E → ℂ) : Sq E := diagonal fun i => q i * star (q i)

variable [Fintype D] [Fintype E] [Fintype F] (p : D → ℂ) (q : E → ℂ) (r : F → ℂ)

omit [Fintype D] in
theorem pureCore_gram :
    pureCore p q r * (pureCore p q r)ᴴ =
      pairMarginal (diagonal p) (privateGram q) (privateGram r) := by
  ext ⟨⟨i, u⟩, ⟨j, v⟩⟩ ⟨⟨s, a⟩, ⟨t, b⟩⟩
  simp only [pureCore, privateGram, pairMarginal, mul_apply, Fintype.sum_prod_type,
    conjTranspose_apply, of_apply, diagonal_apply, ite_and, apply_ite star, star_zero]
  by_cases h : i = j
  · subst j
    by_cases h' : s = t
    · subst t
      simp only [ite_true, ite_mul, zero_mul]
      by_cases hu : u = a <;> by_cases hv : v = b <;> simp [hu, hv, Ne.symm]
      ring
    · simp [h']
  · simp [h]

theorem pureCore_apply (L : Matrix A (D × E) ℂ) (R : Matrix B (D × F) ℂ)
    (a : A) (b : B) (u : E) (v : F) :
    ((L ⊗ₖ R) * pureCore p q r) (a,b) (u,v) =
      ∑ i, L a (i,u) * R b (i,v) * (p i * q u * r v) := by
  simp [mul_apply, pureCore, Fintype.sum_prod_type, ite_and, mul_ite, Finset.sum_ite_eq']

omit [Fintype D] [Fintype F] in
theorem privateGram_unit (hq : ∀ i, q i ≠ 0) : IsUnit (privateGram q) := by
  rw [privateGram, Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro i
  exact (isUnit_iff_ne_zero.mpr (hq i)).mul (isUnit_iff_ne_zero.mpr (hq i)).star

end Residual

namespace PairData
open Residual
variable [Fintype A] [Fintype B] (d : PairData A B)

theorem part_columns (x : d.d.X) :
    piece d.mat x =
    (piece d.L x ⊗ₖ piece d.R x) * pureCore (d.p x) (d.q x) (d.r x) := by
  ext ⟨a, b⟩ ⟨u, v⟩
  rw [pureCore_apply]
  exact d.mat_apply a b x u v

theorem gate_single [Subsingleton d.d.X] (x : d.d.X) :
    d.gate = inFrames (piece d.L x) (piece d.R x)
      (pairMarginal (diagonal (d.p x)) (privateGram (d.q x)) (privateGram (d.r x))) := by
  rw [gate, ← single_piece x, pieceProj, d.part_columns, conjTranspose_mul, inFrames,
    ← pureCore_gram]
  simp only [Matrix.mul_assoc]

end PairData
end
end Holant
