import Holant.ResidualValuedSystem
import Mathlib.FieldTheory.IsAlgClosed.Spectrum

/-!
# Reading a common valuation on a single travelling factor

A nonzero intertwiner gives a common eigenvalue by Cayley–Hamilton.
Apply this to a rank-one matrix on the travelling factor, made from a
right eigenvector and a left eigenvector. The argument does not require
coordinates or a triangularization of any of the other factors.
-/

namespace Holant.Residual
open Matrix Measurement Classical Polynomial
noncomputable section

variable {A D : Type} [Fintype A] [Fintype D] [DecidableEq A] [DecidableEq D]
  {O : ValuationSubring ℂ}

theorem intertwined_polynomial {U V X : Sq A} (h : U * X = X * V) (p : ℂ[X]) :
    aeval U p * X = X * aeval V p := by
  have he (n : ℕ) : U ^ n * X = X * V ^ n := by
    induction n with
    | zero => rw [pow_zero, pow_zero, Matrix.one_mul, Matrix.mul_one]
    | succ n ih =>
      rw [pow_succ, pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, Matrix.add_mul, hp, hq, Matrix.mul_add]
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def,
      Matrix.smul_mul, Matrix.mul_smul, he]

variable [Nonempty A]

theorem common_eigenvalue {U V X : Sq A} (h : U * X = X * V) (hx : X ≠ 0) :
    ∃ c ∈ spectrum ℂ U, c ∈ spectrum ℂ V := by
  have he := intertwined_polynomial h U.charpoly
  rw [aeval_self_charpoly, Matrix.zero_mul] at he
  have hn : 0 ∈ spectrum ℂ (aeval V U.charpoly) := by
    apply (spectrum.zero_mem_iff _).mpr
    intro hu
    exact hx (hu.mul_left_inj.mp (he.symm.trans (Matrix.zero_mul _).symm))
  rw [spectrum.map_polynomial_aeval_of_nonempty _ _
    (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional _ _)] at hn
  obtain ⟨c, hc, hz⟩ := hn
  exact ⟨c, mem_spectrum_iff_isRoot_charpoly.mpr hz, hc⟩

theorem scalar_spectrum (R : Sq A) (z : ℂ) :
    spectrum ℂ (z • R) = (fun a => z * a) '' spectrum ℂ R := by
  have he := spectrum.map_polynomial_aeval_of_nonempty R (C z * X)
    (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional _ _)
  simpa only [map_mul, aeval_C, aeval_X, ← Algebra.smul_def, eval_mul, eval_C, eval_X] using he

theorem UniformValue.intertwiner {R X : Sq A} {a b : ℂ} (h : UniformValue O R)
    (hu : IsUnit R) (hx : X ≠ 0) (he : (a • R) * X = X * (b • R)) :
    O.valuation a = O.valuation b := by
  obtain ⟨c, ha, hb⟩ := common_eigenvalue he hx
  rw [scalar_spectrum] at ha hb
  obtain ⟨u, hU, huc⟩ := ha
  obtain ⟨v, hV, hvc⟩ := hb
  have hh := congrArg O.valuation (huc.trans hvc.symm)
  rw [map_mul, map_mul, h _ hU _ hV] at hh
  have hn : v ≠ 0 := by
    rintro rfl
    exact (spectrum.zero_mem_iff _).mp hV hu
  exact mul_right_cancel₀ (fun h => hn (O.valuation.zero_iff.mp h)) hh

theorem eigenvector {M : Sq D} {a : ℂ} (ha : a ∈ spectrum ℂ M) :
    ∃ x : D → ℂ, x ≠ 0 ∧ M *ᵥ x = a • x := by
  rw [spectrum.mem_iff, ← mulVec_injective_iff_isUnit] at ha
  rw [Function.Injective] at ha
  push Not at ha
  obtain ⟨x, y, he, hn⟩ := ha
  have hz : (algebraMap ℂ (Sq D) a - M) *ᵥ (x - y) = 0 := by
    rw [mulVec_sub, he, sub_self]
  rw [sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec,
    sub_eq_zero] at hz
  exact ⟨x - y, sub_ne_zero.mpr hn, hz.symm⟩

theorem rank_one_move {M : Sq D} {a b : ℂ} (ha : a ∈ spectrum ℂ M)
    (hb : b ∈ spectrum ℂ M) : ∃ P : Sq D, P ≠ 0 ∧ (a • P) * M = M * (b • P) := by
  obtain ⟨x, hx, he⟩ := eigenvector ha
  have ht : b ∈ spectrum ℂ Mᵀ := by
    rw [mem_spectrum_iff_isRoot_charpoly, charpoly_transpose, ← mem_spectrum_iff_isRoot_charpoly]
    exact hb
  obtain ⟨y, hy, hf⟩ := eigenvector ht
  rw [mulVec_transpose] at hf
  refine ⟨vecMulVec x y, fun h => (vecMulVec_eq_zero.mp h).elim hx hy, ?_⟩
  rw [Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul, mul_vecMulVec, he, hf,
    vecMulVec_smul, smul_vecMulVec, smul_comm]

theorem UniformValue.factor {R : Sq A} {M : Sq D} (h : UniformValue O R) (hu : IsUnit R)
    (T : TraceEmbedding D A) (ht : ∀ X Y, X * M = M * Y → T.repr X * R = R * T.repr Y) :
    UniformValue O M := by
  intro a ha b hb
  obtain ⟨P, hp, he⟩ := rank_one_move ha hb
  have hn : T.repr P ≠ 0 := fun h => hp (T.injective (h.trans (map_zero _).symm))
  apply Eq.symm
  apply h.intertwiner hu hn
  rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_smul, ← Matrix.smul_mul, ← map_smul,
    ← map_smul, ← ht _ _ he]

omit [Nonempty A] in
theorem UniformValue.power {R : Sq A} (h : UniformValue O R) {n : ℕ} (hn : 0 < n) :
    UniformValue O (R ^ n) := by
  intro a ha b hb
  rw [spectrum.map_pow_of_pos _ hn] at ha hb
  obtain ⟨u, hu, rfl⟩ := ha
  obtain ⟨v, hv, rfl⟩ := hb
  rw [map_pow, map_pow, h _ hu _ hv]

omit [Nonempty A] in
theorem UniformValue.transpose {R : Sq A} (h : UniformValue O Rᵀ) : UniformValue O R := by
  have he : spectrum ℂ Rᵀ = spectrum ℂ R := by
    ext x; rw [mem_spectrum_iff_isRoot_charpoly, charpoly_transpose, mem_spectrum_iff_isRoot_charpoly]
  unfold UniformValue at h
  rw [he] at h
  exact h

end
end Holant.Residual
