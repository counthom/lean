import Holant.ResidualSectorTest
import Holant.ResidualCrossBlock

/-!
# Sector frames for a full marginal

A test on the first slot forces every active sector projection to be
identity. This argument uses a single exposed family which may include
the projections for every other word as well.
-/

namespace Holant.Residual
open Matrix Classical
open scoped Kronecker
noncomputable section

variable {A B I J : Type} {D : J → Type}

def piece (L : Matrix A (Σ j, D j) ℂ) (j : J) : Matrix A (D j) ℂ :=
  L.submatrix id (Sigma.mk j)

variable [Fintype A] {L : Matrix A (Σ j, D j) ℂ}

theorem piece_frame (hl : Frame L) (j : J) : Frame (piece L j) := by
  apply Matrix.ext
  intro i k
  change (Lᴴ * L) ⟨j, i⟩ ⟨j, k⟩ = _
  rw [hl.eq]
  simp [one_apply]

theorem piece_other (hl : Frame L) {i j : J} (h : i ≠ j) :
    (piece L i)ᴴ * piece L j = 0 := by
  ext x y
  change (Lᴴ * L) ⟨i, x⟩ ⟨j, y⟩ = 0
  rw [hl.eq]
  simp [one_apply, h]

variable [Fintype J] [∀ j, Fintype (D j)]

def pieceProj (L : Matrix A (Σ j, D j) ℂ) (j : J) := piece L j * (piece L j)ᴴ

omit [Fintype J] in
theorem pieceProj_nonzero (hl : Frame L) (j : J) [Nonempty (D j)] : pieceProj L j ≠ 0 := by
  intro he
  have hh := (piece_frame hl j).left
  rw [← pieceProj, he, Matrix.zero_mul] at hh
  have h1 := (piece_frame hl j).eq
  rw [← hh, Matrix.mul_zero] at h1
  exact zero_ne_one h1

omit [Fintype J] in
theorem pieceProj_other (hl : Frame L) {i j : J} (h : i ≠ j) :
    pieceProj L i * pieceProj L j = 0 := by
  rw [pieceProj, pieceProj, Matrix.mul_assoc, ← Matrix.mul_assoc (piece L i)ᴴ,
    piece_other hl h, Matrix.zero_mul, Matrix.mul_zero]

omit [Fintype A] in
theorem pieceProj_sum (L : Matrix A (Σ j, D j) ℂ) : ∑ j, pieceProj L j = L * Lᴴ := by
  ext
  simp [pieceProj, piece, Matrix.sum_apply, mul_apply, Fintype.sum_sigma]

omit [Fintype A] in
theorem single_piece [Subsingleton J] (j : J) : pieceProj L j = L * Lᴴ := by
  rw [← pieceProj_sum, Fintype.sum_eq_single j]
  exact fun i h => (h (Subsingleton.elim i j)).elim

variable [Fintype I] [DecidableEq A] [Nonempty A] {F : I → Sq A}

theorem tested_sector (hf : ReversedTrace F) (hl : Frame L) (hu : L * Lᴴ = 1)
    (hy : ∀ j, pieceProj L j ∈ Set.range F) (j : J) [Nonempty (D j)] :
    pieceProj L j = 1 := by
  have h1 : 1 ∈ Submodule.span ℂ (Set.range F) := by
    rw [← hu, ← pieceProj_sum]
    exact Submodule.sum_mem _ fun x _ => Submodule.subset_span (hy x)
  obtain ⟨i, he⟩ := hy j
  have hn := pieceProj_nonzero hl j
  have hi : IsUnit (pieceProj L j) := by
    rw [← he]
    exact (hf.proportional (jointRanges_of_one_mem_span h1) (he ▸ hn)).1
  apply hi.mul_right_inj.mp
  rw [Matrix.mul_one]
  exact (piece_frame hl j).proj.idem

theorem single_sector (hf : ReversedTrace F) (hl : Frame L) (hu : L * Lᴴ = 1)
    (hy : ∀ j, pieceProj L j ∈ Set.range F) [∀ j, Nonempty (D j)] : Subsingleton J := by
  refine ⟨fun i j => by
    by_contra hn
    have hh := pieceProj_other hl hn
    rw [tested_sector hf hl hu hy i, Matrix.one_mul] at hh
    exact pieceProj_nonzero hl j hh⟩

end
end Holant.Residual
