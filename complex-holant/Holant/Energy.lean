import Holant.Super

/-!
# A two-sided sum of squares

For a balanced pair of completely positive maps the weighted loss is an
explicit sum of squared norms of intertwining errors. In particular there
is a contraction and the equality case identifies all top singular pairs.
This avoids introducing a separate unital channel.
-/

open Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Holant
open Classical

variable {A B I : Type} [Fintype A] [Fintype B] {P : Sq A} {Q : Sq B}

theorem pd_inv_mul [DecidableEq A] (h : P.PosDef) : P⁻¹ * P = 1 :=
  nonsing_inv_mul P ((isUnit_iff_isUnit_det _).mp h.isUnit)

theorem pd_mul_inv [DecidableEq A] (h : P.PosDef) : P * P⁻¹ = 1 :=
  mul_nonsing_inv P ((isUnit_iff_isUnit_det _).mp h.isUnit)

theorem pd_sqrt [DecidableEq A] (h : P.PosDef) : (CFC.sqrt P).PosDef :=
  (CFC.sqrt_nonneg P).posSemidef.posDef_iff_isUnit.mpr
    ((CFC.isUnit_sqrt_iff P h.posSemidef.nonneg).mpr h.isUnit)

theorem pd_sqrt_mul_self [DecidableEq A] (h : P.PosDef) :
    CFC.sqrt P * CFC.sqrt P = P := by
  rw [← sq, CFC.sq_sqrt _ h.posSemidef.nonneg]

omit [Fintype A] in
theorem pd_left_cancel (h : Q.PosDef) {T : Matrix B A ℂ} (ht : Q * T = 0) : T = 0 := by
  rw [← Matrix.one_mul T, ← pd_inv_mul h, Matrix.mul_assoc, ht, Matrix.mul_zero]

omit [Fintype B] in
theorem pd_right_cancel (h : P.PosDef) {T : Matrix B A ℂ} (ht : T * P = 0) : T = 0 := by
  rw [← Matrix.mul_one T, ← pd_mul_inv h, ← Matrix.mul_assoc, ht, Matrix.zero_mul]

/-- Squared Hilbert–Schmidt norm after weighting the two ends of T. -/
def energy (P : Sq A) (Q : Sq B) (T : Matrix B A ℂ) : ℂ := (T * P * Tᴴ * Q).trace

theorem energy_gram [DecidableEq A] [DecidableEq B] (hp : P.PosSemidef) (hq : Q.PosSemidef)
    (T : Matrix B A ℂ) :
    energy P Q T = let Z := CFC.sqrt Q * T * CFC.sqrt P; (Z * Zᴴ).trace := by
  dsimp only [energy]
  rw [conjTranspose_mul, conjTranspose_mul, (CFC.sqrt_nonneg P).posSemidef.isHermitian.eq,
    (CFC.sqrt_nonneg Q).posSemidef.isHermitian.eq]
  have sp : CFC.sqrt P * CFC.sqrt P = P := by rw [← sq, CFC.sq_sqrt _ hp.nonneg]
  have sq' : CFC.sqrt Q * CFC.sqrt Q = Q := by rw [← sq, CFC.sq_sqrt _ hq.nonneg]
  rw [Matrix.mul_assoc (CFC.sqrt Q * T), ← Matrix.mul_assoc (CFC.sqrt P), sp,
    Matrix.mul_assoc (CFC.sqrt Q), trace_mul_comm (CFC.sqrt Q), Matrix.mul_assoc,
    Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, sq']

theorem energy_nonneg (hp : P.PosSemidef) (hq : Q.PosSemidef) (T : Matrix B A ℂ) :
    0 ≤ energy P Q T := by
  rw [energy_gram hp hq]
  exact (posSemidef_self_mul_conjTranspose _).trace_nonneg

theorem energy_eq_zero (hp : P.PosDef) (hq : Q.PosDef) {T : Matrix B A ℂ} :
    energy P Q T = 0 ↔ T = 0 := by
  rw [energy_gram hp.posSemidef hq.posSemidef]
  dsimp only
  rw [trace_mul_conjTranspose_self_eq_zero_iff]
  exact ⟨fun h => pd_left_cancel (pd_sqrt hq) (pd_right_cancel (pd_sqrt hp) h),
    by rintro rfl; simp⟩

theorem energy_pos (hp : P.PosDef) (hq : Q.PosDef) {T : Matrix B A ℂ} (h : T ≠ 0) :
    0 < (energy P Q T).re :=
  (Complex.pos_iff.mp (lt_of_le_of_ne (energy_nonneg hp.posSemidef hq.posSemidef T)
    fun e => h ((energy_eq_zero hp hq).mp e.symm))).1

theorem energy_smul (P : Sq A) (Q : Sq B) (T : Matrix B A ℂ) (r : ℝ) :
    (energy P Q ((r : ℂ) • T)).re = r ^ 2 * (energy P Q T).re := by
  simp only [energy, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
    Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  ring

variable [Fintype I] {F : I → Matrix B A ℂ}

/-- L(P) = Q and L†(Q) = P, for a faithful pair. -/
structure Balanced (F : I → Matrix B A ℂ) (P : Sq A) (Q : Sq B) : Prop where
  left : P.PosDef
  right : Q.PosDef
  fwd : act (kraus F) P = Q
  rev : act (kraus F)ᴴ Q = P

namespace Balanced
variable (h : Balanced F P Q)
include h

theorem flip : Balanced (adjFamily F) Q P := by
  refine ⟨h.right, h.left, ?_, ?_⟩
  · rw [← kraus_adj]; exact h.rev
  · rw [← kraus_adj, conjTranspose_conjTranspose]; exact h.fwd

theorem trace_preserving (Z : Sq A) : (act (kraus F) Z * Q).trace = (Z * P).trace := by
  have he := act_adjoint (kraus F) Zᴴ Q
  rwa [kraus_star, conjTranspose_conjTranspose, conjTranspose_conjTranspose, h.rev] at he

theorem deviation (X : Sq A) (Y : Sq B) (he : act (kraus F) (X * P) = Y * Q) :
    (∑ i, (F i * X - Y * F i) * P * (F i * X - Y * F i)ᴴ) =
      act (kraus F) (X * P * Xᴴ) - Y * Q * Yᴴ := by
  have hadj : act (kraus F) (P * Xᴴ) = Q * Yᴴ := by
    have e := congrArg Matrix.conjTranspose he
    rwa [← kraus_star, conjTranspose_mul, h.left.isHermitian.eq, conjTranspose_mul,
      h.right.isHermitian.eq] at e
  have e (i : I) :
      (F i * X - Y * F i) * P * (F i * X - Y * F i)ᴴ =
      F i * (X * P * Xᴴ) * (F i)ᴴ - Y * (F i * (P * Xᴴ) * (F i)ᴴ) -
      (F i * (X * P) * (F i)ᴴ - Y * (F i * P * (F i)ᴴ)) * Yᴴ := by
    simp only [conjTranspose_sub, conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc]
  simp only [e, Finset.sum_sub_distrib, ← Matrix.mul_sum, ← Matrix.sum_mul]
  simp only [← act_kraus, he, hadj, h.fwd, sub_self, Matrix.zero_mul, sub_zero]
  rw [Matrix.mul_assoc Y]

theorem loss {X : Sq A} {Y : Sq B} (he : act (kraus F) (X * P) = Y * Q) :
    ∑ i, energy P Q (F i * X - Y * F i) = energy P P X - energy Q Q Y := by
  unfold energy
  rw [← trace_sum, ← Matrix.sum_mul, h.deviation _ _ he, Matrix.sub_mul, trace_sub,
    h.trace_preserving]

theorem contraction {X : Sq A} {Y : Sq B} (he : act (kraus F) (X * P) = Y * Q) :
    energy Q Q Y ≤ energy P P X := by
  rw [← sub_nonneg, ← h.loss he]
  exact Finset.sum_nonneg fun _ _ => energy_nonneg h.left.posSemidef h.right.posSemidef _

theorem equality {X : Sq A} {Y : Sq B} (he : act (kraus F) (X * P) = Y * Q)
    (heq : energy P P X = energy Q Q Y) (i : I) : F i * X = Y * F i := by
  have hz := h.loss he
  rw [heq, sub_self] at hz
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => energy_nonneg h.left.posSemidef h.right.posSemidef _)).mp hz i (Finset.mem_univ _)
  exact sub_eq_zero.mp ((energy_eq_zero h.left h.right).mp hi)

end Balanced
end Holant
