import Holant.MeasurementSquares
import Mathlib.Tactic.Abel

/-!
# Reflection and the matrix of the measurement code

The division by two is performed over the integers. No inverse of two is
used modulo q. The matrix works for every positive q, including composite
and even values.
-/

namespace Holant.Measurement
open Matrix

variable {q : ℕ}

theorem SignedFrame.half {B : Matrix (Index q) (Index q) ℤ} (h : SignedFrame q B) :
    ∃ w : Index q → ℤ, (∀ i, 2 * w i = rowSums B i + 1) ∧
      (∃ x, w ⬝ᵥ w = 1 + (q : ℤ) * x) ∧ (∃ y, w ⬝ᵥ rowSums B = 1 + (q : ℤ) * y) := by
  choose w hw using fun i => (h.odd i).add_one
  have he (i) : 2 * w i = rowSums B i + 1 := by rw [hw, two_mul]
  obtain ⟨t, ht⟩ := h.total
  refine ⟨w, he, ⟨4 * (q : ℤ) + 2 * t, ?_⟩, ⟨2 * (4 * (q : ℤ) - 1 + t), ?_⟩⟩
  · have hn : 4 * (w ⬝ᵥ w) = (∑ i, (rowSums B i) ^ 2) +
        2 * (∑ i, rowSums B i) + ∑ _ : Index q, (1 : ℤ) := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      calc
        _ = (2 * w i) ^ 2 := by ring
        _ = _ := by rw [he]; ring
    rw [h.norm, ht] at hn
    simp only [Finset.sum_const, Finset.card_univ, Index, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, mul_one] at hn
    linarith
  · have hn : 2 * (w ⬝ᵥ rowSums B) =
        (∑ i, (rowSums B i) ^ 2) + ∑ i, rowSums B i := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_assoc, he]
      ring
    rw [h.norm, ht] at hn
    linarith

section Reflection
variable {D R : Type*} [Fintype D] [DecidableEq D] [CommRing R]

def reflection (w : D → R) : Matrix D D R :=
  1 - (vecMulVec w w + vecMulVec w w)

theorem reflection_orthogonal {w : D → R} (h : w ⬝ᵥ w = 1) :
    reflection w * (reflection w)ᵀ = 1 := by
  have hp : vecMulVec w w * vecMulVec w w = vecMulVec w w := by
    rw [vecMulVec_mul_vecMulVec, h, one_smul]
  simp only [reflection, transpose_sub, transpose_one, transpose_add, transpose_vecMulVec,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul,
    Matrix.mul_one, hp]
  abel

theorem reflection_send {w u : D → R} (h : w ⬝ᵥ u = 1)
    (he : ∀ i, 2 * w i = u i + 1) : reflection w *ᵥ u = (fun _ => -1) := by
  rw [reflection, sub_mulVec, one_mulVec, add_mulVec, vecMulVec_mulVec, h,
    MulOpposite.op_one, one_smul]
  funext i
  rw [Pi.sub_apply, Pi.add_apply, ← two_mul, he]
  abel

end Reflection

theorem SignedFrame.mod_gram {B : Matrix (Index q) (Index q) ℤ} (h : SignedFrame q B) :
    (Int.castRingHom (ZMod q)).mapMatrix B * ((Int.castRingHom (ZMod q)).mapMatrix B)ᵀ = -1 := by
  let f := Int.castRingHom (ZMod q)
  have he : (f.mapMatrix B)ᵀ = f.mapMatrix Bᵀ := rfl
  change f.mapMatrix B * (f.mapMatrix B)ᵀ = -1
  rw [he, ← map_mul, h.gram]
  have hs (c : ℤ) (M : Matrix (Index q) (Index q) ℤ) :
      f.mapMatrix (c • M) = f c • f.mapMatrix M := by
    ext i j
    exact f.map_mul c (M i j)
  have hc : f (4 * q - 1) = -1 := by simp [f]
  rw [hs, hc, map_one, neg_one_smul]

theorem mod_rowSums (B : Matrix (Index q) (Index q) ℤ) :
    (Int.castRingHom (ZMod q)).mapMatrix B *ᵥ (fun _ => 1) =
      fun i => (rowSums B i : ZMod q) := by
  funext i
  simp [rowSums, Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply]

theorem mod_dot {x y : Index q → ℤ} {t : ℤ} (h : x ⬝ᵥ y = 1 + (q : ℤ) * t) :
    (fun i => (x i : ZMod q)) ⬝ᵥ (fun i => (y i : ZMod q)) = 1 := by
  have he := congrArg (fun z : ℤ => (z : ZMod q)) h
  simpa [dotProduct, ZMod.natCast_self] using he

/-- Lemma 12.5, first part. -/
theorem exists_code_matrix (hq : 0 < q) :
    ∃ A : Matrix (Index q) (Index q) (ZMod q), A * Aᵀ = -1 ∧
      A *ᵥ (fun _ => 1) = (fun _ => -1) := by
  obtain ⟨B, hb⟩ := exists_signedFrame hq
  obtain ⟨w, he, ⟨x, hx⟩, ⟨y, hy⟩⟩ := hb.half
  let v : Index q → ZMod q := fun i => w i
  let M := (Int.castRingHom (ZMod q)).mapMatrix B
  refine ⟨reflection v * M, ?_, ?_⟩
  · have hm : M * Mᵀ = -1 := hb.mod_gram
    have hr : reflection v * (reflection v)ᵀ = 1 := reflection_orthogonal (mod_dot hx)
    rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (reflection v) M,
      hm, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, hr]
  · rw [← Matrix.mulVec_mulVec, show M = _ from rfl, mod_rowSums]
    apply reflection_send (mod_dot hy)
    intro i
    simpa using congrArg (fun z : ℤ => (z : ZMod q)) (he i)

end Holant.Measurement
