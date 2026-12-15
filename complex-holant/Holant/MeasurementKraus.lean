import Holant.MeasurementRays
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Finite projective order of a Kraus map

If a positive power of a Kraus map is a nonzero scalar multiple of the
identity, every Kraus matrix lies on one line spanned by an invertible matrix.
For a scalar channel the sum of the squares of all Kraus commutators vanishes.
This proves the assertion without choosing a minimal Kraus family.
-/

namespace Holant.Measurement
open Matrix
open scoped ComplexOrder
noncomputable section

variable {I J D : Type*} [Fintype I] [Fintype J] [Fintype D]

def kraus (K : I → Matrix D D ℂ) : Module.End ℂ (Matrix D D ℂ) where
  toFun X := ∑ i, K i * X * (K i)ᴴ
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c X := by simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]; rfl

theorem kraus_apply (K : I → Matrix D D ℂ) (X : Matrix D D ℂ) :
    kraus K X = ∑ i, K i * X * (K i)ᴴ := rfl

theorem kraus_mul (K : I → Matrix D D ℂ) (L : J → Matrix D D ℂ) :
    kraus K * kraus L = kraus (fun p : I × J => K p.1 * L p.2) := by
  apply LinearMap.ext
  intro X
  simp only [Module.End.mul_apply, kraus_apply, Fintype.sum_prod_type, Matrix.sum_mul,
    Matrix.mul_sum, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem gram_sum_zero {K : I → Matrix D D ℂ} (h : ∑ i, K i * (K i)ᴴ = 0) : ∀ i, K i = 0 := by
  have ht := congrArg Matrix.trace h
  rw [trace_sum, trace_zero] at ht
  have hn (i : I) (_ : i ∈ Finset.univ) : 0 ≤ (K i * (K i)ᴴ).trace :=
    (posSemidef_self_mul_conjTranspose _).trace_nonneg
  exact fun i => trace_mul_conjTranspose_self_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg hn).mp ht i (Finset.mem_univ _))

variable [DecidableEq D]

theorem kraus_pow (K : I → Matrix D D ℂ) (n : ℕ) :
    ∃ L : (Fin n → I) → Matrix D D ℂ, kraus K ^ n = kraus L := by
  induction n with
  | zero =>
    refine ⟨fun _ => 1, ?_⟩
    apply LinearMap.ext
    intro X
    rw [pow_zero, Module.End.one_apply, kraus_apply, Fintype.sum_unique]
    simp
  | succ n ih =>
    obtain ⟨L, hl⟩ := ih
    let e := Fin.consEquiv (n := n) (fun _ => I)
    let M (p : I × (Fin n → I)) := K p.1 * L p.2
    refine ⟨fun v => M (e.symm v), ?_⟩
    rw [pow_succ', hl, kraus_mul]
    apply LinearMap.ext
    intro X
    rw [kraus_apply, kraus_apply]
    apply Fintype.sum_equiv e
    intro p
    rw [e.symm_apply_apply]

/-- A direct quadratic identity for commutators, valid for arbitrary K and X. -/
theorem kraus_commutator (K : I → Matrix D D ℂ) (X : Matrix D D ℂ) :
    (∑ i, (K i * X - X * K i) * (K i * X - X * K i)ᴴ) =
      kraus K (X * Xᴴ) - kraus K X * Xᴴ -
        (X * kraus K Xᴴ - X * kraus K 1 * Xᴴ) := by
  simp only [kraus_apply, Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [conjTranspose_sub, conjTranspose_mul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_one, Matrix.mul_assoc]
  exact sub_sub_sub_comm _ _ _ _

variable [Nonempty D]

theorem scalar_channel {K : I → Matrix D D ℂ} {c : ℂ}
    (h : ∀ X, kraus K X = c • X) (i : I) : ∃ a : ℂ, K i = a • (1 : Matrix D D ℂ) := by
  apply scalar_of_commute_all
  intro X
  have he := kraus_commutator K X
  simp only [h, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, sub_self] at he
  exact sub_eq_zero.mp (gram_sum_zero (K := fun j => K j * X - X * K j) he i)

/-- The left inverse need only be completely positive up to a nonzero scalar. -/
theorem proportional_of_kraus_inverse {K : I → Matrix D D ℂ} {L : J → Matrix D D ℂ}
    {c : ℂ} (hc : c ≠ 0) (h : ∀ X, (kraus L * kraus K) X = c • X) :
    ∃ i, IsUnit (K i) ∧ ∀ j, ∃ d : ℂ, K j = d • K i := by
  rw [kraus_mul] at h
  let M (p : J × I) := L p.1 * K p.2
  have hne : ∃ p, M p ≠ 0 := by
    by_contra! hz
    have hh := h 1
    change kraus M 1 = c • (1 : Matrix D D ℂ) at hh
    simp only [kraus_apply, hz, Matrix.zero_mul, Finset.sum_const_zero] at hh
    exact (smul_ne_zero hc (one_ne_zero : (1 : Matrix D D ℂ) ≠ 0)) hh.symm
  obtain ⟨⟨p, i⟩, hpi⟩ := hne
  obtain ⟨a, ha⟩ := scalar_channel h (p, i)
  change L p * K i = a • (1 : Matrix D D ℂ) at ha
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hpi (ha.trans (zero_smul _ _))
  have hu : IsUnit (L p * K i) := by
    rw [ha, isUnit_iff_isUnit_det, det_smul, det_one, mul_one]
    exact (isUnit_iff_ne_zero.mpr ha0).pow _
  refine ⟨i, isUnit_of_mul_isUnit_right hu, fun j => ?_⟩
  obtain ⟨b, hb⟩ := scalar_channel h (p, j)
  change L p * K j = b • (1 : Matrix D D ℂ) at hb
  refine ⟨b / a, (isUnit_of_mul_isUnit_left hu).mul_right_inj.mp ?_⟩
  rw [hb, Matrix.mul_smul, ha, smul_smul, div_mul_cancel₀ _ ha0]

theorem proportional_of_kraus_power {K : I → Matrix D D ℂ} {n : ℕ} {c : ℂ}
    (hn : 0 < n) (hc : c ≠ 0) (h : ∀ X, (kraus K ^ n) X = c • X) :
    ∃ i, IsUnit (K i) ∧ ∀ j, ∃ d : ℂ, K j = d • K i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨L, hl⟩ := kraus_pow K m
  rw [pow_succ, hl] at h
  exact proportional_of_kraus_inverse hc h

end
end Holant.Measurement
