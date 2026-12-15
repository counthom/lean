import Holant.ResidualLegRank

/-!
# Every sector of a triangle occurs at the first mode

A sector cannot silently disappear when a triangular purification is
viewed in the first flattening. Its private columns recover the original
nonzero pure core after applying the sector projection.
-/

namespace Holant
open Matrix Classical
open scoped Kronecker
noncomputable section

variable {A B C I : Type}

namespace Residual

def firstMode (Y : Matrix (A × B) C ℂ) : Matrix A (B × C) ℂ :=
  of fun i p => Y (i, p.1) p.2

theorem firstMode_injective : Function.Injective (firstMode (A := A) (B := B) (C := C)) := by
  intro X Y h
  ext ⟨i, j⟩ k
  exact congrArg (fun M => M i (j, k)) h

theorem firstMode_mul [Fintype A] [Fintype B] [DecidableEq B] (P : Sq A)
    (Y : Matrix (A × B) C ℂ) : firstMode ((P ⊗ₖ 1) * Y) = P * firstMode Y := by
  ext i j
  simp [mul_apply, firstMode, Fintype.sum_prod_type, one_apply]

theorem piece_mul {D : I → Type} [Fintype B] (M : Matrix A B ℂ)
    (Y : Matrix B (Σ i, D i) ℂ) (i : I) : piece (M * Y) i = M * piece Y i := rfl

end Residual

namespace PairData
open Residual
variable [Fintype A] [Fintype B] (d : PairData A B)
  {W : Matrix C d.d.aux ℂ}

theorem first_total (W : Matrix C d.d.aux ℂ) :
    (∑ x, pieceProj d.L x) * firstMode (d.mat * Wᴴ) = firstMode (d.mat * Wᴴ) := by
  rw [pieceProj_sum, ← firstMode_mul, mat, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← mul_kronecker_mul, d.left_frame.left, Matrix.one_mul]

theorem first_active [Fintype C] (hw : Frame W) (x : d.d.X) :
    pieceProj d.L x * firstMode (d.mat * Wᴴ) ≠ 0 := by
  intro h
  have he : (pieceProj d.L x ⊗ₖ (1 : Sq B)) * (d.mat * Wᴴ) = 0 := by
    apply firstMode_injective
    rw [firstMode_mul, h]
    rfl
  have ht := congrArg (· * W) he
  rw [Matrix.mul_assoc, Matrix.mul_assoc d.mat, hw.eq, Matrix.mul_one, Matrix.zero_mul] at ht
  have hc := congrArg (fun M => piece M x) ht
  have hf := piece_frame d.left_frame x
  rw [piece_mul, d.part_columns, ← Matrix.mul_assoc, ← mul_kronecker_mul, pieceProj,
    hf.left, Matrix.one_mul] at hc
  have hh := congrArg (fun M => (piece d.L x ⊗ₖ piece d.R x)ᴴ * M) hc
  rw [← Matrix.mul_assoc, (hf.kron (piece_frame d.right_frame x)).eq, Matrix.one_mul] at hh
  have hz : pureCore (d.p x) (d.q x) (d.r x) = 0 := hh.trans (Matrix.mul_zero _)
  let s := d.d.s₀ x
  let u := d.d.u₀ x
  let v := d.d.v₀ x
  have hn := congrArg (fun M => M ((s, u), (s, v)) (u, v)) hz
  simp only [pureCore, of_apply, and_self, ite_true, Matrix.zero_apply] at hn
  exact d.coeff_ne_zero ⟨x, u, v⟩ s hn

theorem first_rank_le [Subsingleton d.d.X] [Fintype C] (x : d.d.X)
    (W : Matrix C d.d.aux ℂ) :
    (firstMode (d.mat * Wᴴ)).rank ≤ Fintype.card (d.d.S x) * Fintype.card (d.d.U x) := by
  have he := d.first_total W
  rw [Fintype.sum_eq_single x (fun y h => (h (Subsingleton.elim _ _)).elim), pieceProj] at he
  have hh := (rank_mul_le_left (piece d.L x * (piece d.L x)ᴴ) (firstMode (d.mat * Wᴴ))).trans
    ((rank_mul_le_left _ _).trans (rank_le_card_width _))
  rwa [he, Fintype.card_prod] at hh

end PairData
end
end Holant
