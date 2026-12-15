import Holant.ResidualTraceDetector

/-!
# Trace detection through specialization of the atom algebra

The structure constants of multiplication and the operator entries
may each have one common denominator. At all nonexceptional values
the operator is identified, in a varying basis, with a fixed inner
automorphism. At the limit either both representing matrices have
trace zero or neither does.
-/

namespace Holant.Residual.Detector
open Matrix Module Classical Polynomial
noncomputable section

variable {K I D : Type} [Field K] [Fintype D] [DecidableEq D]
  [Fintype I] [DecidableEq I]

/-- Matrix of the bilinear form using just multiplication and the action.
The three summation indices give the trace of Z ↦ φ(Z)(XY). -/
def formula {R : Type} [CommRing R] (μ : I → I → I → R) (P : Matrix I I R) : Matrix I I R :=
  Matrix.of fun i j => ∑ k, ∑ l, ∑ m, P l k * μ i j m * μ l m k

variable (b : AlgebraBasis I D K) (M : (Matrix D D K)ˣ)

def structureCoeffs (i j k : I) := b.repr (b i * b j) k

def automorphism : Matrix I I K :=
  Matrix.of fun l k => b.repr (M.val * b k * M.inv) l

omit [Fintype I] in
theorem identity : automorphism b 1 = 1 := by
  ext i j
  simp [automorphism, Matrix.one_apply, Finsupp.single_apply, eq_comm]

omit [DecidableEq D] [DecidableEq I] in
theorem multiply (X Y : Matrix D D K) (k : I) :
    (∑ l, ∑ m, b.repr X l * b.repr Y m * structureCoeffs b l m k) = b.repr (X * Y) k := by
  have he : b.repr (X * Y) =
      b.repr ((∑ l, b.repr X l • b l) * (∑ m, b.repr Y m • b m)) := by
    rw [b.sum_repr, b.sum_repr]
  rw [he, Matrix.sum_mul]
  simp only [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, map_sum, map_smul,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, structureCoeffs]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring

theorem intrinsic_formula : formula (structureCoeffs b) (automorphism b M) = form b M := by
  ext i j
  rw [formula, Matrix.of_apply, intrinsic, LinearMap.trace_eq_matrix_trace K b, Matrix.trace]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [diag_apply, LinearMap.toMatrix_apply]
  have he := multiply b (M.val * b k * M.inv) (b i * b j) k
  refine he.trans ?_
  change b.repr (M.val * b k * M.inv * (b i * b j)) k =
    b.repr (M.val * b k * (M.inv * b i * b j)) k
  simp only [Matrix.mul_assoc]

omit [DecidableEq I] in
theorem scaled_formula (μ : I → I → I → K) (P : Matrix I I K) (u v : K)
    (hm : ∀ i j k, μ i j k = u * structureCoeffs b i j k)
    (hp : ∀ i j, P i j = v * automorphism b M i j) :
    formula μ P = (v * u ^ 2) • formula (structureCoeffs b) (automorphism b M) := by
  ext i j
  simp only [formula, Matrix.of_apply, hp, hm, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun m _ => by ring

variable (μ : I → I → I → K[X]) (P : Matrix I I K[X]) (v : K[X])

/-- Evaluated coefficients at a parameter, before clearing the two
denominators. The scalar u describes the denominator of multiplication. -/
def Presents (t u : K) :=
  (∀ i j k, (μ i j k).eval t = u * structureCoeffs b i j k) ∧
  ∀ i j, (P i j).eval t = v.eval t * automorphism b M i j

omit [Fintype I] in
theorem Presents.identity_action {b : AlgebraBasis I D K} {M : (Matrix D D K)ˣ}
    {μ : I → I → I → K[X]} {P : Matrix I I K[X]} {v : K[X]} {t u : K}
    (h : Presents b M μ P v t u) : Presents b 1 μ (v • 1) v t u := by
  refine ⟨h.1, fun i j => ?_⟩
  rw [identity, Matrix.smul_apply, smul_eq_mul, eval_mul]
  by_cases hj : i = j <;> simp [Matrix.one_apply, hj]

omit [DecidableEq D] in
theorem eval_formula (t : K) :
    (formula μ P).det.eval t =
      (formula (fun i j k => (μ i j k).eval t) (P.map (fun p => p.eval t))).det := by
  rw [← coe_evalRingHom, RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, formula, Matrix.of_apply, map_sum, map_mul]

theorem Presents.det {b : AlgebraBasis I D K} {M : (Matrix D D K)ˣ}
    {μ : I → I → I → K[X]} {P : Matrix I I K[X]} {v : K[X]} {t u : K}
    (h : Presents b M μ P v t u) :
    (formula μ P).det.eval t =
      (v.eval t * u ^ 2) ^ Fintype.card I * (form b M).det := by
  rw [eval_formula, scaled_formula b M _ (P.map (fun p => p.eval t)) u (v.eval t) h.1 h.2, intrinsic_formula, det_smul]

theorem constant_polynomial {s : Set K} (hs : s.Infinite)
    (h : ∀ t ∈ s, ∃ (c : AlgebraBasis I D K) (u : K), Presents c M μ P v t u) :
    (formula μ P).det * C (form b 1).det = (formula μ (v • 1)).det * C (form b M).det := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply hs.mono
  intro t ht
  obtain ⟨c, u, hc⟩ := h t ht
  change eval t _ = eval t _
  rw [eval_mul, eval_mul, eval_C, eval_C, hc.det, hc.identity_action.det,
    mul_assoc, mul_assoc, invariant b c M]

/-- Trace vanishing is preserved in either direction, in all
characteristics not dividing the atom dimension. -/
theorem specialize [Nonempty I] {s : Set K} (hs : s.Infinite)
    (h : ∀ t ∈ s, ∃ (c : AlgebraBasis I D K) (u : K), Presents c M μ P v t u)
    {t u : K} {N : (Matrix D D K)ˣ} (h0 : Presents b N μ P v t u)
    (hu : u ≠ 0) (hv : v.eval t ≠ 0) (hr : (Fintype.card D : K) ≠ 0) :
    M.val.trace = 0 ↔ N.val.trace = 0 := by
  have he := congrArg (eval t) (constant_polynomial b M μ P v hs h)
  rw [eval_mul, eval_mul, eval_C, eval_C, h0.det, h0.identity_action.det, mul_assoc, mul_assoc] at he
  have hd := mul_left_cancel₀ (pow_ne_zero _ (mul_ne_zero hv (pow_ne_zero _ hu))) he
  rw [mul_comm (form b N).det] at hd
  have hh := mul_left_cancel₀ (identity_regular b hr) hd
  rw [← detects b M, ← detects b N, hh]

end
end Holant.Residual.Detector
