import Holant.ResidualDoubled

/-!
# Disjoint groups give commuting actions

An action on the first slot can be transferred through a marginal
exactly when it can be transferred through its purification. Regrouping
the purification lets the two disjoint transfers act on separate slots.
-/

namespace Holant.Residual
open Matrix
open scoped Kronecker
noncomputable section

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

def cutRight (Z : Matrix (A × B × C) D ℂ) : Matrix (A × B) (C × D) ℂ :=
  of fun i j => Z (i.1, i.2, j.1) j.2

def cutMiddle (Z : Matrix (A × B × C) D ℂ) : Matrix (A × C) (B × D) ℂ :=
  of fun i j => Z (i.1, j.1, i.2) j.2

omit [Fintype A] [Fintype B] in
theorem dropRight_gram (Z : Matrix (A × B × C) D ℂ) :
    dropRight (Z * Zᴴ) = cutRight Z * (cutRight Z)ᴴ := by
  ext
  simp only [dropRight, cutRight, mul_apply, conjTranspose_apply, of_apply, Fintype.sum_prod_type]

omit [Fintype A] [Fintype C] in
theorem dropMiddle_gram (Z : Matrix (A × B × C) D ℂ) :
    dropMiddle (Z * Zᴴ) = cutMiddle Z * (cutMiddle Z)ᴴ := by
  ext
  simp only [dropMiddle, cutMiddle, mul_apply, conjTranspose_apply, of_apply, Fintype.sum_prod_type]

variable [DecidableEq A] [DecidableEq B] {X X' : Sq A}

omit [Fintype D] in
theorem move_product {Y Y' : Sq B} {Z : Matrix (A × B) D ℂ}
    (h : (X ⊗ₖ 1) * Z = (1 ⊗ₖ Y) * Z) (h' : (X' ⊗ₖ 1) * Z = (1 ⊗ₖ Y') * Z) :
    ((X * X') ⊗ₖ 1) * Z = (1 ⊗ₖ (Y' * Y)) * Z := by
  calc
    ((X * X') ⊗ₖ (1 : Sq B)) * Z = (X ⊗ₖ (1 : Sq B)) * ((X' ⊗ₖ (1 : Sq B)) * Z) := by
      rw [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one]
    _ = ((1 : Sq A) ⊗ₖ Y') * ((X ⊗ₖ (1 : Sq B)) * Z) := by
      rw [h', ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
        ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    _ = ((1 : Sq A) ⊗ₖ (Y' * Y)) * Z := by rw [h, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]

theorem Transfers.mul {H : Sq (A × B)} (h : Transfers H X) (h' : Transfers H X') :
    Transfers H (X * X') := by
  obtain ⟨Y, he⟩ := h
  obtain ⟨Y', he'⟩ := h'
  exact ⟨Y' * Y, move_product he he'⟩

theorem commute_transfer {Y Y' : Sq B} {H : Sq (A × B)} (hu : IsUnit (partialLeft H))
    (h : (X ⊗ₖ 1) * H = (1 ⊗ₖ Y) * H) (h' : (X' ⊗ₖ 1) * H = (1 ⊗ₖ Y') * H)
    (hc : Y * Y' = Y' * Y) : X * X' = X' * X := by
  apply hu.mul_left_inj.mp
  rw [← partialLeft_mul, ← partialLeft_mul, move_product h h', move_product h' h, hc]

variable [DecidableEq C] {Z : Matrix (A × B × C) D ℂ}

theorem transfer_right (h : Transfers (dropRight (Z * Zᴴ)) X) :
    ∃ Y : Sq B, (X ⊗ₖ 1) * (Z * Zᴴ) = (1 ⊗ₖ (Y ⊗ₖ 1)) * (Z * Zᴴ) := by
  rw [dropRight_gram, transfers_gram] at h
  obtain ⟨Y, hy⟩ := h
  refine ⟨Y, ?_⟩
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
  apply congrArg (· * Zᴴ)
  ext ⟨i, j, k⟩ l
  have he := congrArg (fun M => M (i, j) (k, l)) hy
  simpa [cutRight, mul_apply, Fintype.sum_prod_type, one_apply] using he

theorem transfer_middle (h : Transfers (dropMiddle (Z * Zᴴ)) X) :
    ∃ Y : Sq C, (X ⊗ₖ 1) * (Z * Zᴴ) = (1 ⊗ₖ (1 ⊗ₖ Y)) * (Z * Zᴴ) := by
  rw [dropMiddle_gram, transfers_gram] at h
  obtain ⟨Y, hy⟩ := h
  refine ⟨Y, ?_⟩
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
  apply congrArg (· * Zᴴ)
  ext ⟨i, j, k⟩ l
  have he := congrArg (fun M => M (i, k) (j, l)) hy
  simpa [cutMiddle, mul_apply, Fintype.sum_prod_type, one_apply] using he

theorem transfer_disjoint (hu : IsUnit (partialLeft (Z * Zᴴ)))
    (h : Transfers (dropRight (Z * Zᴴ)) X) (h' : Transfers (dropMiddle (Z * Zᴴ)) X') :
    X * X' = X' * X ∧ Transfers (Z * Zᴴ) (X * X') := by
  obtain ⟨Y, he⟩ := transfer_right h
  obtain ⟨Y', he'⟩ := transfer_middle h'
  refine ⟨commute_transfer hu he he' ?_, _, move_product he he'⟩
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.one_mul, Matrix.mul_one]

end
end Holant.Residual
