import Holant.MeasurementOneInput
import Holant.MeasurementTwoLevels

/-!
# Changing the proof frame on each multiplicity space

An invertible change on the second factors leaves every first-factor
matrix and the partial exchanges unchanged. This allows the proof frame
of the second algebra to be chosen after the matrix units of the first.
-/

namespace Holant.Measurement.Corners
open Matrix
open scoped Kronecker
noncomputable section

variable {W B I : Type} {D T : B → Type}
  [Fintype W] [∀ b, Fintype (D b)] [∀ b, DecidableEq (D b)]
  [∀ b, Fintype (T b)] [∀ b, DecidableEq (T b)]
  (S : Corners W (fun b => D b × T b)) (U : ∀ b, RayMatrix (T b))

def reframe : Corners W (fun b => D b × T b) where
  put b := S.put b * (1 ⊗ₖ (U b).val)
  read b := (1 ⊗ₖ ((U b)⁻¹).val) * S.read b
  same b := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (S.read b), S.same, Matrix.mul_one,
      ← mul_kronecker_mul, Matrix.mul_one, Units.inv_mul, one_kronecker_one]
  other b c h := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (S.read b), S.other _ _ h, Matrix.mul_zero,
      Matrix.zero_mul]

theorem reframe_first (b : B) (X : Sq (D b)) :
    (S.reframe U).into b (X ⊗ₖ 1) = S.into b (X ⊗ₖ 1) := by
  simp only [into, reframe]
  rw [← Matrix.mul_assoc, Matrix.mul_assoc (S.put b), Matrix.mul_assoc (S.put b),
    ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one,
    Units.mul_inv]

theorem reframe_one (b : B) : (S.reframe U).into b 1 = S.into b 1 := by
  simpa only [one_kronecker_one] using S.reframe_first U b 1

theorem reframe_swap (b : B) : (S.reframe U).partialSwap b = S.partialSwap b := by
  simp only [partialSwap, swapFirst_units, into_sum, pair_kron, reframe_first]

variable [∀ b, Nonempty (T b)] {k : Subfield ℂ} {Γ : Menu}
  {a : Bundle I} {w : Bundle W} {r : Bundle B} {M : ∀ b, I → Sq (D b)}

theorem display_first_reframe (h : SectorDisplay k Γ r a w S.first M) :
    SectorDisplay k Γ r a w (S.reframe U).first M := by
  have he (b) (X : Sq (D b)) : ((S.reframe U).first b).repr X = (S.first b).repr X :=
    S.reframe_first U b X
  simp only [SectorDisplay, he]
  exact h

end
end Holant.Measurement.Corners
