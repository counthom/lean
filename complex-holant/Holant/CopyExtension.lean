import Holant.CopyCoordinates
import Holant.Interaction

/-!
# Trace correction commutes with extension by zero

The first, second and third contractions cancel injection against
retraction. The zeroth power in an iteration acts only on the cup.
-/

open Matrix
noncomputable section
namespace Holant.Jets.Pattern
open Multiplication

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
  {J : Matrix A B ℂ} {L : Matrix B A ℂ}

theorem extend_mul (e : L*J = 1) (X Y : Sq B) :
    (J*X*L)*(J*Y*L) = J*(X*Y)*L := by
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc L J,e,Matrix.one_mul]

theorem gram_change (e : L*J = 1) (T : Letters B ℂ) :
    gram (unpack (change J L (tensor T))) = Lᵀ * gram T * L := by
  ext i j
  change ((unpack _ i)*(unpack _ j)).trace = _
  rw [change_apply,change_apply,Matrix.sum_mul,trace_sum,Matrix.mul_apply]
  simp only [Matrix.mul_sum,trace_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Matrix.smul_mul,Matrix.mul_smul,trace_smul,
    extend_mul e,Interaction.tr_sim e,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,
    gram,of_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem cube_change (e : L*J = 1) (T : Letters B ℂ) (i : A) :
    cube (unpack (change J L (tensor T))) i =
      Lᵀ * (∑ b, L b i • cube T b) * L := by
  ext j k
  change ((unpack _ i)*(unpack _ k)*(unpack _ j)).trace = _
  rw [change_apply,change_apply,change_apply,Matrix.sum_mul,Matrix.sum_mul,trace_sum,
    Matrix.mul_sum,Matrix.sum_mul,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Matrix.smul_mul,Matrix.mul_smul,trace_sum,
    trace_smul,extend_mul e,Interaction.tr_sim e,smul_eq_mul,Matrix.smul_apply,
    Matrix.mul_apply,Matrix.transpose_apply,cube,of_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro s _
  ring

variable [DecidableEq A]

omit [DecidableEq A] in
theorem cup_gram (e : L*J = 1) (C G : Sq B) :
    cupChange J C * (Lᵀ * G * L) = J * (C * G) * L := by
  have ht : Jᵀ * Lᵀ = 1 := by rw [← Matrix.transpose_mul,e,transpose_one]
  simp only [cupChange,Matrix.mul_assoc,← Matrix.mul_assoc Jᵀ Lᵀ,ht,Matrix.one_mul]

theorem power_mul (e : L*J = 1) (X : Sq B) (n : ℕ) :
    (J*X*L)^n * J = J * X^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Matrix.mul_assoc,ih,pow_succ']
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc L J,e,Matrix.one_mul]

theorem advance_change (e : L*J = 1) (C : Sq B) (T : Letters B ℂ) (n : ℕ) :
    advance (cupChange J C) (unpack (change J L (tensor T))) n =
      unpack (change J L (tensor (advance C T n))) := by
  funext i
  rw [advance,gram_change e,cup_gram e,cube_change e,Matrix.mul_assoc,cup_gram e,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,power_mul e,change_apply]
  simp only [advance,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]

theorem sequence_change (e : L*J = 1) (C : Sq B) (T : Letters B ℂ) (l : List ℕ) :
    sequence (cupChange J C) (unpack (change J L (tensor T))) l =
      unpack (change J L (tensor (sequence C T l))) := by
  induction l generalizing T with
  | nil => rfl
  | cons n l ih => rw [Multiplication.sequence,advance_change e,ih,Multiplication.sequence]

end Holant.Jets.Pattern
