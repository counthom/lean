import Holant.ResidualCross
import Holant.Rectangular

/-!
# Changing frames in the diagonal joint contraction

The second frame can be rectangular. Only the first frame must fill
its physical space for the transported contraction to be invertible.
-/

namespace Holant.Residual
open Matrix Measurement Classical
open scoped Kronecker
noncomputable section

variable {A B D E : Type}

def onMatrices (L : Matrix A D ℂ) := L ⊗ₖ L.map star

variable [Fintype D] [Fintype E]

def inFrames (L : Matrix A D ℂ) (R : Matrix B E ℂ) (H : Sq (D × E)) : Sq (A × B) :=
  (L ⊗ₖ R) * H * (L ⊗ₖ R)ᴴ

theorem doubled_frames (L : Matrix A D ℂ) (R : Matrix B E ℂ) (H : Sq (D × E)) :
    doubled (inFrames L R H) = onMatrices L * doubled H * (onMatrices R)ᵀ := by
  let e : ((D × E) × (D × E)) ≃ ((E × E) × (D × D)) :=
    { toFun := fun z => ((z.2.2, z.1.2), (z.2.1, z.1.1))
      invFun := fun z => ((z.2.2, z.1.2), (z.2.1, z.1.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  ext ⟨i, k⟩ ⟨s, t⟩
  simp only [inFrames, doubled, of_apply, mul_apply, Finset.sum_mul, ← Fintype.sum_prod_type']
  apply Fintype.sum_equiv e
  intro x
  simp only [e, Equiv.coe_fn_mk, onMatrices, kroneckerMap_apply, conjTranspose_apply,
    transpose_apply, map_apply, star_mul]
  ring

variable [Fintype A]

theorem realigned_frame {L : Matrix A D ℂ} (hl : Frame L) (X : Sq (D × D)) :
    realigned (onMatrices L * X * (onMatrices L)ᴴ) =
      (L ⊗ₖ L) * realigned X * (L ⊗ₖ L)ᴴ := by
  let S : Corners A (fun _ : Unit => D) :=
    { put := fun _ => L
      read := fun _ => Lᴴ
      same := fun _ => hl.eq
      other := fun _ _ h => (h (Subsingleton.elim _ _)).elim }
  have he := S.realigned_into () X
  have hh : (L.map star)ᴴ = Lᵀ := by ext; simp
  rw [onMatrices, conjTranspose_kronecker, conjTranspose_kronecker, hh]
  exact he

variable [Fintype B] {L : Matrix A D ℂ} {R : Matrix B E ℂ}

theorem jointCross_frames (hl : Frame L) (hr : Frame R) (H K : Sq (D × E)) :
    jointCross (inFrames L R H) (inFrames L R K) =
      (L ⊗ₖ L) * jointCross H K * (L ⊗ₖ L)ᴴ := by
  have hR : Frame (onMatrices R) := hr.kron hr.conjugate
  have hR' : (onMatrices R)ᵀ * (onMatrices R)ᵀᴴ = 1 := hR.rightInverse
  rw [jointCross, doubled_frames, doubled_frames, conjTranspose_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (onMatrices R)ᵀ, hR', Matrix.mul_one, conjTranspose_mul,
    ← Matrix.mul_assoc, Matrix.mul_assoc (onMatrices L), realigned_frame hl, jointCross]

variable [DecidableEq A] [DecidableEq D]

omit [Fintype B] [Fintype E] in
theorem frame_unit (hl : Frame L) (hf : L * Lᴴ = 1) {X : Sq D} (hu : IsUnit X) :
    IsUnit (L * X * Lᴴ) := by
  apply isUnit_of_mul_isUnit_left (y := L * X⁻¹ * Lᴴ)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (L * X), hl.eq,
    Matrix.mul_one, Matrix.mul_assoc L, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu),
    Matrix.mul_one, hf]
  exact isUnit_one

theorem jointCross_unit_frames (hl : Frame L) (hr : Frame R) (hf : L * Lᴴ = 1)
    {H : Sq (D × E)} (hu : IsUnit (jointCross H H)) :
    IsUnit (jointCross (inFrames L R H) (inFrames L R H)) := by
  rw [jointCross_frames hl hr]
  exact frame_unit (hl.kron hl)
    (by rw [conjTranspose_kronecker, ← mul_kronecker_mul, hf, one_kronecker_one]) hu

end
end Holant.Residual
