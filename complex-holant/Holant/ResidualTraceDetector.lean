import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

/-!
# A determinant detecting a zero trace on a transported atom

Write φ for conjugation by M on a full matrix algebra A. The trace
on A of right multiplication by XY composed with φ gives a bilinear
form B. This form is nonsingular exactly when M has nonzero trace.
Taking its determinant relative to the analogous form for the identity
gives a basis-independent invariant, without alternating powers.
-/

namespace Holant.Residual.Detector
open Matrix Module Classical
noncomputable section

variable {K I D : Type} [Field K] [Fintype D] [DecidableEq D]
  [Fintype I] [DecidableEq I]

abbrev AlgebraBasis (I D K : Type) [Field K] := Basis I K (Matrix D D K)

def sandwich (U V : Matrix D D K) : Matrix D D K →ₗ[K] Matrix D D K where
  toFun Z := U * Z * V
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem sandwich_trace (U V : Matrix D D K) :
    LinearMap.trace K _ (sandwich U V) = U.trace * V.trace := by
  rw [LinearMap.trace_eq_matrix_trace K (stdBasis K D D)]
  have he (i j : D) : (U * single i j (1 : K) * V) i j = U i i * V j j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [mul_single_apply_same, mul_one]
    · exact fun k _ hk => by rw [mul_single_apply_of_ne _ _ _ _ _ hk, zero_mul]
    · simp
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, LinearMap.toMatrix_apply,
    stdBasis_eq_single, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => he j i

variable (b c : AlgebraBasis I D K) (M : (Matrix D D K)ˣ)

def form : Matrix I I K := Matrix.of fun i j =>
  M.val.trace * (M.inv * b i * b j).trace

omit [Fintype I] [DecidableEq I] in
theorem intrinsic (i j : I) :
    form b M i j = LinearMap.trace K _ (sandwich M.val (M.inv * b i * b j)) :=
  (sandwich_trace _ _).symm

omit [DecidableEq I] in
theorem evaluate (x y : I → K) :
    x ⬝ᵥ ((form b M) *ᵥ y) =
      M.val.trace * (M.inv * (b.equivFun.symm x) * (b.equivFun.symm y)).trace := by
  simp only [form, Matrix.mulVec, dotProduct, Matrix.of_apply, Basis.equivFun_symm_apply,
    Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The nonzero direction holds without a condition on the characteristic. -/
theorem regular (h : M.val.trace ≠ 0) : IsUnit (form b M) := by
  rw [← mulVec_injective_iff_isUnit]
  intro x y he
  have hh (X : Matrix D D K) :
      (M.inv * X * b.equivFun.symm x).trace = (M.inv * X * b.equivFun.symm y).trace := by
    apply mul_left_cancel₀ h
    simpa only [evaluate, b.equivFun.symm_apply_apply] using
      congrArg (fun v => (b.equivFun X) ⬝ᵥ v) he
  apply b.equivFun.symm.injective
  ext i j
  have hu : M.inv * M.val = 1 := M.inv_val
  have hk := hh (M.val * single j i 1)
  rwa [← Matrix.mul_assoc M.inv, hu, Matrix.one_mul, trace_single_mul, trace_single_mul,
    one_smul, one_smul] at hk

theorem detects [Nonempty I] : (form b M).det = 0 ↔ M.val.trace = 0 := by
  constructor
  · intro hn
    by_contra ht
    exact ((isUnit_iff_isUnit_det _).mp (regular b M ht)).ne_zero hn
  · intro h
    have hz : form b M = 0 := by ext; simp [form, h]
    rw [hz, det_zero]

theorem identity_regular (h : (Fintype.card D : K) ≠ 0) :
    (form b 1).det ≠ 0 :=
  ((isUnit_iff_isUnit_det _).mp (regular b 1 (by rwa [Units.val_one, trace_one]))).ne_zero

def change : Matrix I I K := Matrix.of fun i j => b.equivFun (c j) i

omit [DecidableEq I] in
theorem congruence : form c M = (change b c)ᵀ * (form b M * change b c) := by
  ext i j
  have he := evaluate b M (b.equivFun (c i)) (b.equivFun (c j))
  rw [b.equivFun.symm_apply_apply, b.equivFun.symm_apply_apply] at he
  rw [form, Matrix.of_apply, ← he]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, transpose_apply, change,
    Matrix.of_apply, form]

theorem invariant :
    (form c M).det * (form b 1).det = (form c 1).det * (form b M).det := by
  rw [congruence b c M, congruence b c 1, det_mul, det_mul, det_mul, det_mul]
  ring

end
end Holant.Residual.Detector
