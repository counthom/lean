import Holant.ResidualTripleSlice

/-!
# A product upper bound on the rank of the first flattening

When a tested triangle has just one sector, any two nonzero contractions
on the other slots control its first-mode rank. The two contractions can
be chosen independently.
-/

namespace Holant
open Matrix Classical
open scoped Kronecker
noncomputable section

variable {A B C I D E : Type}

namespace Residual

theorem single_outer_piece {U : I → Type} [Fintype I] [∀ i, Fintype (U i)]
    [Subsingleton I] (L : Matrix A (Σ i, U i) ℂ) (R : Matrix B (Σ i, U i) ℂ) (i : I) :
    L * Rᴴ = piece L i * (piece R i)ᴴ := by
  ext a b
  rw [mul_apply, Fintype.sum_sigma, Fintype.sum_eq_single i]
  · rfl
  · exact fun j h => (h (Subsingleton.elim j i)).elim

theorem rank_through [Fintype A] [Fintype B] [Fintype D] [Fintype E]
    [DecidableEq D] [DecidableEq E] {L : Matrix A D ℂ} {U : Matrix D A ℂ}
    {R : Matrix E B ℂ} {V : Matrix B E ℂ} (hl : U * L = 1) (hr : R * V = 1)
    (X : Matrix D E ℂ) : X.rank ≤ (L * X * R).rank := by
  have he : U * (L * X * R) * V = X := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hl, Matrix.one_mul,
      Matrix.mul_assoc, hr, Matrix.mul_one]
  have hh := (rank_mul_le_left (U * (L * X * R)) V).trans (rank_mul_le_right _ _)
  rwa [he] at hh

end Residual

namespace PairData
open Residual
variable [Fintype A] [Fintype B] [Fintype C] (d : PairData A B)
  {W : Matrix C d.d.aux ℂ} (hw : Frame W) [Subsingleton d.d.X]

omit [Fintype C] in
theorem single_triangle (x : d.d.X) (W : Matrix C d.d.aux ℂ) :
    d.mat * Wᴴ = (piece d.L x ⊗ₖ piece d.R x) *
      pureCore (d.p x) (d.q x) (d.r x) * (piece W x)ᴴ := by
  rw [single_outer_piece d.mat W x, part_columns]

theorem third_lower (x : d.d.X) {v : C → ℂ} (hv : closeThird (d.mat * Wᴴ) v ≠ 0) :
    Fintype.card (d.d.S x) ≤ (closeThird (d.mat * Wᴴ) v).rank := by
  rw [d.single_triangle x, closeThird_frames] at hv ⊢
  apply le_trans _ (rank_through (piece_frame d.left_frame x).eq
    (piece_frame d.right_frame x).rightInverse _)
  apply closeThird_rank (d.hp x) (d.hq x) (d.hr x)
  intro h
  exact hv (by rw [h, Matrix.mul_zero, Matrix.zero_mul])

include hw

theorem middle_lower (x : d.d.X) {u : B → ℂ} (hu : closeMiddle (d.mat * Wᴴ) u ≠ 0) :
    Fintype.card (d.d.U x) ≤ (closeMiddle (d.mat * Wᴴ) u).rank := by
  rw [d.single_triangle x, closeMiddle_frames] at hu ⊢
  apply le_trans _ (rank_through (piece_frame d.left_frame x).eq (piece_frame hw x).eq _)
  apply closeMiddle_rank (d.hp x) (d.hq x) (d.hr x)
  intro h
  exact hu (by rw [h, Matrix.mul_zero, Matrix.zero_mul])

theorem first_product_bound (x : d.d.X) {u : B → ℂ} {v : C → ℂ}
    (hu : closeMiddle (d.mat * Wᴴ) u ≠ 0) (hv : closeThird (d.mat * Wᴴ) v ≠ 0) :
    (firstMode (d.mat * Wᴴ)).rank ≤
      (closeThird (d.mat * Wᴴ) v).rank * (closeMiddle (d.mat * Wᴴ) u).rank :=
  (d.first_rank_le x W).trans (Nat.mul_le_mul (d.third_lower x hv) (d.middle_lower hw x hu))

end PairData
end
end Holant
