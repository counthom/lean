import Holant.ResidualTriple

/-!
# Nonzero contractions of a single-sector triangle

Closing the third slot leaves a full copy of the first shared index.
Closing the middle slot leaves a full copy of the other shared index.
A single diagonal minor suffices for each lower bound.
-/

namespace Holant.Residual
open Matrix Classical
open scoped Kronecker
noncomputable section

variable {A B C D E F : Type} [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F]

def closeThird (Y : Matrix (A × B) C ℂ) (z : C → ℂ) : Matrix A B ℂ :=
  of fun i j => (Y *ᵥ z) (i, j)

def closeMiddle (Y : Matrix (A × B) C ℂ) (z : B → ℂ) : Matrix A C ℂ :=
  of fun i k => ∑ j, Y (i, j) k * z j

omit [Fintype B] in
theorem closeThird_frames (L : Matrix A D ℂ) (R : Matrix B E ℂ) (T : Matrix (D × E) F ℂ)
    (Q : Matrix F C ℂ) (z : C → ℂ) :
    closeThird ((L ⊗ₖ R) * T * Q) z = L * closeThird T (Q *ᵥ z) * Rᵀ := by
  ext i j
  simp only [closeThird, of_apply, ← mulVec_mulVec]
  generalize T *ᵥ (Q *ᵥ z) = u
  simp only [of_apply, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, mul_apply,
    transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype C] in
theorem closeMiddle_frames (L : Matrix A D ℂ) (R : Matrix B E ℂ) (T : Matrix (D × E) F ℂ)
    (Q : Matrix F C ℂ) (z : B → ℂ) :
    closeMiddle ((L ⊗ₖ R) * T * Q) z = L * closeMiddle T (Rᵀ *ᵥ z) * Q := by
  ext i k
  simp only [closeMiddle, of_apply, mulVec, dotProduct, Fintype.sum_prod_type,
    kroneckerMap_apply, mul_apply, transpose_apply, Finset.mul_sum, Finset.sum_mul]
  simp only [← Fintype.sum_prod_type']
  let e : (B × F × D × E) ≃ (F × D × E × B) :=
    { toFun := fun z => (z.2.1, z.2.2.1, z.2.2.2, z.1)
      invFun := fun z => (z.2.2.2, z.1, z.2.1, z.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  apply Fintype.sum_equiv e
  intro x
  simp only [e, Equiv.coe_fn_mk]
  ring

omit [Fintype D] in
theorem closeThird_core (p : D → ℂ) (q : E → ℂ) (r : F → ℂ) (z : E × F → ℂ) (i j u v) :
    closeThird (pureCore p q r) z (i, u) (j, v) =
      if i = j then p i * q u * r v * z (u, v) else 0 := by
  by_cases h : i = j <;> simp [h, closeThird, pureCore, mulVec, dotProduct, Fintype.sum_prod_type,
    ite_and, ite_mul]

omit [Fintype E] in
theorem closeMiddle_core (p : D → ℂ) (q : E → ℂ) (r : F → ℂ) (z : D × F → ℂ) (i u w v) :
    closeMiddle (pureCore p q r) z (i, u) (w, v) =
      if u = w then p i * q w * r v * z (i, v) else 0 := by
  by_cases h : u = w <;> simp [h, closeMiddle, pureCore, Fintype.sum_prod_type, ite_and, ite_mul]

variable {p : D → ℂ} {q : E → ℂ} {r : F → ℂ}
  (hp : ∀ i, p i ≠ 0) (hq : ∀ u, q u ≠ 0) (hr : ∀ v, r v ≠ 0)
include hp hq hr

theorem closeThird_rank {z : E × F → ℂ} (h : closeThird (pureCore p q r) z ≠ 0) :
    Fintype.card D ≤ (closeThird (pureCore p q r) z).rank := by
  have hn : z ≠ 0 := by
    rintro rfl
    apply h
    ext
    simp [closeThird]
  obtain ⟨⟨u, v⟩, huv⟩ := Function.ne_iff.mp hn
  let c (i) := p i * q u * r v * z (u, v)
  have he : (closeThird (pureCore p q r) z).submatrix (fun i => (i, u)) (fun j => (j, v)) =
      diagonal c := by
    ext
    simp only [submatrix_apply, closeThird_core, diagonal_apply, c]
  have hu : IsUnit (diagonal c) := Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i =>
    isUnit_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (hp i) (hq u)) (hr v)) huv))
  have hs := rank_submatrix_le (closeThird (pureCore p q r) z) (fun i => (i, u)) (fun j => (j, v))
  rwa [he, rank_of_isUnit _ hu] at hs

theorem closeMiddle_rank {z : D × F → ℂ} (h : closeMiddle (pureCore p q r) z ≠ 0) :
    Fintype.card E ≤ (closeMiddle (pureCore p q r) z).rank := by
  have hn : z ≠ 0 := by
    rintro rfl
    apply h
    ext
    simp [closeMiddle]
  obtain ⟨⟨i, v⟩, hiv⟩ := Function.ne_iff.mp hn
  let c (u) := p i * q u * r v * z (i, v)
  have he : (closeMiddle (pureCore p q r) z).submatrix (fun u => (i, u)) (fun w => (w, v)) =
      diagonal c := by
    ext
    simp only [submatrix_apply, closeMiddle_core, diagonal_apply, c]
    split <;> simp_all
  have hu : IsUnit (diagonal c) := Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun u =>
    isUnit_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (hp i) (hq u)) (hr v)) hiv))
  have hs := rank_submatrix_le (closeMiddle (pureCore p q r) z) (fun u => (i, u)) (fun w => (w, v))
  rwa [he, rank_of_isUnit _ hu] at hs

end
end Holant.Residual
