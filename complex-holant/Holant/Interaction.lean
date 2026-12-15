import Holant.CyclicCurve
import Holant.Complex

/-!
# A polynomial invariant of a pair of loops

N(X) vanishes on products. The scalar trace of its square is invariant
under separate similarities and can be evaluated before or after taking
an orbit-closure point.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Interaction
open Classical

variable {A B : Type} [Fintype A] [Fintype B] {G X : Sq (A × B)}

def left (X : Sq (A × B)) : Sq A := of fun i j => ∑ s, X (i,s) (j,s)
def right (X : Sq (A × B)) : Sq B := of fun i j => ∑ s, X (s,i) (s,j)
def defect (X : Sq (A × B)) : Sq (A × B) := X.trace • X - left X ⊗ₖ right X
def delta (X : Sq (A × B)) : ℂ := (defect X * defect X).trace

omit [Fintype A] in
theorem left_kron (Y : Sq A) (Z : Sq B) : left (Y ⊗ₖ Z) = Z.trace • Y := by
  ext i j
  simp [left,Matrix.trace,Finset.mul_sum,mul_comm]

omit [Fintype B] in
theorem right_kron (Y : Sq A) (Z : Sq B) : right (Y ⊗ₖ Z) = Y.trace • Z := by
  ext i j
  simp [right,Matrix.trace,Finset.sum_mul]

theorem product (h : Factors (A := A) (B := B) (R := ℂ) X) : defect X = 0 := by
  obtain ⟨Y,Z,rfl⟩ := (kronecker_iff_minors X).mpr ((factors_iff_minorLaw _).mp h)
  change defect (Y ⊗ₖ Z) = 0
  rw [defect,trace_kronecker,left_kron,right_kron,smul_kronecker,kronecker_smul,
    smul_smul,mul_comm,sub_self]

theorem zero (h : Factors (A := A) (B := B) (R := ℂ) X) : delta X = 0 := by
  rw [delta,product h,Matrix.zero_mul,trace_zero]

theorem delta_scale (c : ℂ) (X : Sq (A × B)) :
    delta (c • X) = ((c*c)*(c*c)) * delta X := by
  have hl : left (c • X) = c • left X := by ext; simp [left,Finset.mul_sum]
  have hr : right (c • X) = c • right X := by ext; simp [right,Finset.mul_sum]
  have hd : defect (c • X) = (c*c) • defect X := by
    rw [defect,hl,hr,trace_smul,smul_kronecker,kronecker_smul,smul_smul,defect,smul_sub,
      smul_smul,smul_smul,smul_eq_mul]
    congr 2
    ring
  rw [delta,hd,Matrix.smul_mul,Matrix.mul_smul,smul_smul,trace_smul,smul_eq_mul,delta]

theorem kron_induction {C : Sq (A × B) → Prop} (M : Sq (A × B))
    (zero : C 0) (add : ∀ X Y, C X → C Y → C (X+Y)) (kron : ∀ X Y, C (X ⊗ₖ Y)) : C M := by
  induction M using Matrix.induction_on' with
  | h_zero => exact zero
  | h_add M N hm hn => exact add _ _ hm hn
  | h_std_basis i j z =>
    obtain ⟨i,p⟩ := i
    obtain ⟨j,q⟩ := j
    have h : single i j z ⊗ₖ single p q 1 = single (i,p) (j,q) z :=
      (single_kronecker_single i j p q z 1).trans (by rw [mul_one])
    rw [← h]
    exact kron _ _

section
variable [DecidableEq A] [DecidableEq B] {C D : Type} [Fintype C] [Fintype D]
  {U : Matrix C A ℂ} {R : Matrix A C ℂ} {V : Matrix D B ℂ} {S : Matrix B D ℂ}

omit [Fintype B] [DecidableEq B] in
theorem tr_sim (h : R*U = 1) (Y : Sq A) : (U*Y*R).trace = Y.trace := by
  rw [trace_mul_comm,← Matrix.mul_assoc,h,Matrix.one_mul]

theorem partial_sim (hu : R*U = 1) (hv : S*V = 1) (X : Sq (A × B)) :
    left ((U ⊗ₖ V)*X*(R ⊗ₖ S)) = U*(left X)*R ∧
    right ((U ⊗ₖ V)*X*(R ⊗ₖ S)) = V*(right X)*S := by
  induction X using kron_induction with
  | zero =>
    constructor <;> ext <;> simp [left,right,mul_apply]
  | add X Y hx hy =>
    have hl {E F : Type} [Fintype F] (P Q : Sq (E × F)) : left (P+Q) = left P + left Q := by
      ext; simp [left,Finset.sum_add_distrib]
    have hr {E F : Type} [Fintype E] (P Q : Sq (E × F)) : right (P+Q) = right P + right Q := by
      ext; simp [right,Finset.sum_add_distrib]
    simp only [Matrix.mul_add,Matrix.add_mul,hl,hr,hx.1,hx.2,hy.1,hy.2,and_self]
  | kron X Y =>
    rw [← mul_kronecker_mul,← mul_kronecker_mul,left_kron,right_kron,tr_sim hu,tr_sim hv,
      left_kron,right_kron]
    simp only [Matrix.mul_smul,Matrix.smul_mul,and_self]

theorem delta_sim (hu : R*U = 1) (hv : S*V = 1) (X : Sq (A × B)) :
    delta ((U ⊗ₖ V)*X*(R ⊗ₖ S)) = delta X := by
  have hg : (R ⊗ₖ S)*(U ⊗ₖ V) = 1 := by rw [← mul_kronecker_mul,hu,hv,one_kronecker_one]
  obtain ⟨hl,hr⟩ := partial_sim hu hv X
  have he : defect ((U ⊗ₖ V)*X*(R ⊗ₖ S)) = (U ⊗ₖ V)*defect X*(R ⊗ₖ S) := by
    rw [defect,hl,hr,tr_sim hg,defect,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,
      Matrix.smul_mul,← mul_kronecker_mul,← mul_kronecker_mul]
  rw [delta,he,← Matrix.mul_assoc,← Matrix.mul_assoc, Matrix.mul_assoc _ (R ⊗ₖ S),
    hg,Matrix.mul_one,Matrix.mul_assoc (U ⊗ₖ V),tr_sim hg,delta]

omit [Fintype B] [DecidableEq B] in
theorem power_supported [DecidableEq C] (hu : R*U = 1) (Y : Sq A) {m : ℕ} (hm : 0 < m) :
    (U*Y*R)^m = U*Y^m*R := by
  induction m, hm using Nat.le_induction with
  | base => rw [pow_one,pow_one]
  | succ m hm ih =>
    rw [pow_succ,ih,← Matrix.mul_assoc,← Matrix.mul_assoc, Matrix.mul_assoc _ R,
      hu,Matrix.mul_one,Matrix.mul_assoc U,pow_succ]

theorem delta_retract [DecidableEq C] [DecidableEq D] (hu : R*U = 1) (hv : S*V = 1) (X : Sq (A × B)) {m : ℕ} (hm : 0 < m) :
    delta (((U ⊗ₖ V)*X*(R ⊗ₖ S))^m) = delta (X^m) := by
  have hh : (R ⊗ₖ S)*(U ⊗ₖ V) = 1 := by rw [← mul_kronecker_mul,hu,hv,one_kronecker_one]
  rw [power_supported hh _ hm,delta_sim hu hv]

end
variable [DecidableEq A] [DecidableEq B] {U R : Sq A} {V S : Sq B}

omit [Fintype B] [DecidableEq B] in
theorem pow_sim (hu : R*U = 1) (Y : Sq A) (m : ℕ) :
    (U*Y*R)^m = U*Y^m*R := by
  induction m with
  | zero => rw [pow_zero,pow_zero,Matrix.mul_one,mul_eq_one_comm.mp hu]
  | succ m ih =>
    rw [pow_succ,ih,← Matrix.mul_assoc,← Matrix.mul_assoc, Matrix.mul_assoc _ R,
      hu,Matrix.mul_one,Matrix.mul_assoc U,pow_succ]

theorem delta_pow_sim (hu : R*U = 1) (hv : S*V = 1) (X : Sq (A × B)) (m : ℕ) :
    delta (((U ⊗ₖ V)*X*(R ⊗ₖ S))^m) = delta (X^m) := by
  have hh : (R ⊗ₖ S)*(U ⊗ₖ V) = 1 := by rw [← mul_kronecker_mul,hu,hv,one_kronecker_one]
  rw [pow_sim hh,delta_sim hu hv]

end Holant.Interaction
