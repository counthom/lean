import Holant.ResidualSlotFamily

/-!
# A nonzero pair slice determines the common ray

If all matrix units can be moved in both directions, a nonzero slice
has a right inverse and a left inverse. A second slice obeying the same
moves is proportional by the scalar commutant. The two index types
need not be identified.
-/

namespace Holant.Residual
open Matrix Measurement Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- A nonsingular rectangular pairing with a two-sided inverse. -/
def NonsingularPair (M : Matrix A B ℂ) : Prop :=
  ∃ R : Matrix B A ℂ, M * R = 1 ∧ R * M = 1

structure BothWays (r : Sq A → Sq B → Prop) : Prop where
  left : ∀ X, ∃ Y, r X Y
  right : ∀ Y, ∃ X, r X Y

def Intertwines (r : Sq A → Sq B → Prop) (M : Matrix A B ℂ) : Prop :=
  ∀ X Y, r X Y → X * M = M * Yᵀ

variable {r : Sq A → Sq B → Prop} {M N : Matrix A B ℂ}

omit [DecidableEq B] in
theorem right_inverse_of_units (hn : M ≠ 0)
    (h : ∀ X : Sq A, ∃ Y : Sq B, X * M = M * Yᵀ) : ∃ R : Matrix B A ℂ, M * R = 1 := by
  obtain ⟨i, j, hij⟩ : ∃ i j, M i j ≠ 0 := by
    by_contra! h
    exact hn (Matrix.ext h)
  choose Y hy using fun a => h (single a i 1)
  let R : Matrix B A ℂ := of fun k a => (Y a)ᵀ k j * (M i j)⁻¹
  refine ⟨R, ?_⟩
  ext a b
  rw [mul_apply]
  simp only [R, of_apply, ← mul_assoc, ← Finset.sum_mul]
  rw [← mul_apply, ← hy]
  by_cases hab : a = b
  · subst b
    rw [single_mul_apply_same, one_mul, mul_inv_cancel₀ hij, one_apply_eq]
  · simp [mul_apply, one_apply, hab, Ne.symm hab]

theorem BothWays.nonsingular (h : BothWays r) (ht : Intertwines r M) (hn : M ≠ 0) :
    NonsingularPair M := by
  obtain ⟨R, hr⟩ := right_inverse_of_units hn (fun X => by
    obtain ⟨Y, he⟩ := h.left X
    exact ⟨Y, ht X Y he⟩)
  have hn' : Mᵀ ≠ 0 := by
    intro he
    exact hn (by rw [← M.transpose_transpose, he, transpose_zero])
  obtain ⟨L, hl⟩ := right_inverse_of_units hn' (fun Y => by
    obtain ⟨X, he⟩ := h.right Y
    have hh := congrArg Matrix.transpose (ht X Y he)
    rw [transpose_mul, transpose_mul, transpose_transpose] at hh
    exact ⟨X, hh.symm⟩)
  have he : Lᵀ * M = 1 := by rw [← M.transpose_transpose, ← transpose_mul, hl, transpose_one]
  have hh : Lᵀ = R := by rw [← Matrix.mul_one Lᵀ, ← hr, ← Matrix.mul_assoc, he, Matrix.one_mul]
  exact ⟨R, hr, hh ▸ he⟩

theorem BothWays.proportional [Nonempty A] (h : BothWays r) (ht : Intertwines r M)
    (hs : Intertwines r N) (hn : M ≠ 0) : ∃ c : ℂ, N = c • M := by
  obtain ⟨R, hr, hl⟩ := h.nonsingular ht hn
  have hc (X : Sq A) : N * R * X = X * (N * R) := by
    obtain ⟨Y, he⟩ := h.left X
    have hk : R * X = Yᵀ * R := by
      calc
        _ = R * X * M * R := by rw [Matrix.mul_assoc, hr, Matrix.mul_one]
        _ = _ := by
          rw [Matrix.mul_assoc R X, ht X Y he, ← Matrix.mul_assoc R M, hl, Matrix.one_mul]
    rw [Matrix.mul_assoc, hk, ← Matrix.mul_assoc, ← hs X Y he, Matrix.mul_assoc]
  obtain ⟨c, hh⟩ := scalar_of_commute_all hc
  exact ⟨c, by rw [← Matrix.mul_one N, ← hl, ← Matrix.mul_assoc, hh, Matrix.smul_mul, Matrix.one_mul]⟩

theorem NonsingularPair.card (h : NonsingularPair M) : Fintype.card A = Fintype.card B := by
  obtain ⟨R, hr, hl⟩ := h
  have ha := (rank_mul_le_left M R).trans (rank_le_card_width M)
  have hb := (rank_mul_le_left R M).trans (rank_le_card_width R)
  rw [hr, rank_one] at ha
  rw [hl, rank_one] at hb
  exact le_antisymm ha hb

end
end Holant.Residual
