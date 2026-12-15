import Holant.CopyLift
import Holant.FrameLimit
import Holant.ProjectJets

/-!
# Multiplications on a moving summand

Write a multiplication as a matrix with two input indices. A rectangular
change is also used to extend a tensor by zero along a chosen complement.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Jets.Pattern
open Multiplication

abbrev ProductMap (A : Type) := Matrix A (A × A) ℂ

variable {A B D I H : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]

def tensor (T : Letters A ℂ) : ProductMap A := of fun j i => T i.1 j i.2
def unpack (T : ProductMap A) : Letters A ℂ := fun i => of fun j k => T j (i,k)

def change (J : Matrix A B ℂ) (L : Matrix B A ℂ) (M : ProductMap B) : ProductMap A :=
  J * M * (L ⊗ₖ L)

def cupChange (J : Matrix A B ℂ) (C : Sq B) : Sq A := J * C * Jᵀ

omit [DecidableEq A] [DecidableEq B] [DecidableEq D] [Fintype A] in
theorem change_comp (J : Matrix A B ℂ) (L : Matrix B A ℂ)
    (U : Matrix B D ℂ) (V : Matrix D B ℂ) (T : ProductMap D) :
    change J L (change U V T) = change (J * U) (V * L) T := by
  simp only [change,Matrix.mul_assoc,← mul_kronecker_mul]

omit [DecidableEq A] [DecidableEq B] [DecidableEq D] [Fintype A] in
theorem cup_comp (J : Matrix A B ℂ) (U : Matrix B D ℂ) (T : Sq D) :
    cupChange J (cupChange U T) = cupChange (J * U) T := by
  simp only [cupChange,Matrix.transpose_mul,Matrix.mul_assoc]

omit [DecidableEq A] in
theorem change_cancel {J : Matrix A B ℂ} {L : Matrix B A ℂ} (e : L*J = 1)
    (T : ProductMap B) : change L J (change J L T) = T := by
  rw [change_comp,e,change,one_kronecker_one,Matrix.one_mul,Matrix.mul_one]

omit [DecidableEq A] in
theorem cup_cancel {J : Matrix A B ℂ} {L : Matrix B A ℂ} (e : L*J = 1)
    (T : Sq B) : cupChange L (cupChange J T) = T := by
  rw [cup_comp,e,cupChange,transpose_one,Matrix.one_mul,Matrix.mul_one]

omit [DecidableEq A] [DecidableEq B] [Fintype A] in
theorem change_apply (J : Matrix A B ℂ) (L : Matrix B A ℂ) (T : Letters B ℂ)
    (i : A) : unpack (change J L (tensor T)) i =
      ∑ b, L b i • (J * T b * L) := by
  ext j k
  simp only [unpack,change,tensor,of_apply,Matrix.mul_apply,
    kroneckerMap,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Fintype.sum_prod_type,
    Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem standard (U V : Sq A) : change U V (tensor (Multiplication.copy A ℂ)) =
    tensor (fun i => U * column V i * V) := by
  have he (i : A) : (∑ b, V b i • Multiplication.copy A ℂ b) = column V i := by
    ext j k
    by_cases h : j = k
    · subst k
      simp [Matrix.sum_apply,Multiplication.copy,column]
    simp [Matrix.sum_apply,Multiplication.copy,column,h]
  ext j ⟨i,k⟩
  have hi := change_apply U V (Multiplication.copy A ℂ) i
  rw [show (∑ b, V b i • (U * Multiplication.copy A ℂ b * V)) =
      U * (∑ b, V b i • Multiplication.copy A ℂ b) * V from by
    simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul],he] at hi
  exact congrArg (fun M => M j k) hi

omit [DecidableEq A] [DecidableEq B] [Fintype A] in
theorem poly_change {X : Type*} {c : X → I → ℂ}
    {J : X → Matrix A B ℂ} {L : X → Matrix B A ℂ} {M : X → ProductMap B}
    (j : PolyMatrix c J) (l : PolyMatrix c L) (m : PolyMatrix c M) :
    PolyMatrix c (fun x => change (J x) (L x) (M x)) :=
  (j.mul m).mul (l.kron l)

omit [DecidableEq A] [DecidableEq B] [Fintype A] in
theorem poly_cup {X : Type*} {c : X → I → ℂ}
    {J : X → Matrix A B ℂ} {M : X → Sq B} (j : PolyMatrix c J) (m : PolyMatrix c M) :
    PolyMatrix c (fun x => cupChange (J x) (M x)) :=
  (j.mul m).mul j.transpose

end Holant.Jets.Pattern
