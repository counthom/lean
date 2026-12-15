import Holant.MeasurementKraus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Unitary representatives from projective order

An orthonormal Kraus family with finite projective order contains one matrix.
Finite projective order of its adjoint times itself then fixes the normalizing
constant and recovers the paired gate and the conjugation.
-/

namespace Holant.Measurement
open Matrix
open scoped Kronecker ComplexOrder
noncomputable section

variable {I D : Type*} [Fintype I] [Fintype D] [DecidableEq D] [Nonempty D]

theorem scalar_of_positive_power {H : Matrix D D ℂ} (hH : H.PosSemidef)
    {m : ℕ} (hm : 0 < m) {a : ℂ} (hp : H ^ m = a • (1 : Matrix D D ℂ)) :
    ∃ b : ℂ, H = b • (1 : Matrix D D ℂ) := by
  let f := Unitary.conjStarAlgAut ℂ (Matrix D D ℂ) (star hH.1.eigenvectorUnitary)
  have he : f H = diagonal (fun i => (hH.1.eigenvalues i : ℂ)) :=
    hH.1.conjStarAlgAut_star_eigenvectorUnitary
  have hd := congrArg f hp
  rw [map_pow, he, diagonal_pow, map_smul, map_one] at hd
  have hev (i : D) : (hH.1.eigenvalues i : ℂ) ^ m = a := by
    simpa using congrArg (fun M => M i i) hd
  obtain ⟨j⟩ := ‹Nonempty D›
  have heq (i : D) : hH.1.eigenvalues i = hH.1.eigenvalues j := by
    apply (pow_left_inj₀ (hH.eigenvalues_nonneg _) (hH.eigenvalues_nonneg _) hm.ne').mp
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow, Complex.ofReal_pow, hev, hev]
  have hf : Function.Injective f := f.injective
  refine ⟨hH.1.eigenvalues j, hf ?_⟩
  rw [he, map_smul, map_one, smul_one_eq_diagonal]
  exact congrArg diagonal (funext fun i => congrArg Complex.ofReal (heq i))

/-- Hilbert–Schmidt orthonormality. -/
def HSOrthonormal (K : I → Matrix D D ℂ) : Prop :=
  (∀ i, ((K i)ᴴ * K i).trace = 1) ∧ (∀ i j, i ≠ j → ((K i)ᴴ * K j).trace = 0)

/-- Intrinsic finite order up to scalars on the full matrix space. -/
def ProjectiveOrder (L : Module.End ℂ (Matrix D D ℂ)) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ c : ℂ, c ≠ 0 ∧ ∀ X, (L ^ n) X = c • X

theorem hs_singleton {K : I → Matrix D D ℂ} (hK : HSOrthonormal K)
    (hp : ProjectiveOrder (kraus K)) :
    ∃ i, IsUnit (K i) ∧ ∀ j, j = i := by
  obtain ⟨n, hn, c, hc, h⟩ := hp
  obtain ⟨i, hi, hpro⟩ := proportional_of_kraus_power hn hc h
  refine ⟨i, hi, fun j => ?_⟩
  by_contra hj
  obtain ⟨a, ha⟩ := hpro j
  have hz := hK.2 i j (Ne.symm hj)
  rw [ha, Matrix.mul_smul, trace_smul, hK.1, smul_eq_mul, mul_one] at hz
  have ht := hK.1 j
  rw [ha, hz, zero_smul, Matrix.mul_zero, trace_zero] at ht
  exact zero_ne_one ht

theorem hs_normalized {K : I → Matrix D D ℂ} (hK : HSOrthonormal K)
    (hp : ProjectiveOrder (kraus K))
    (ha : ProjectiveOrder (kraus (fun i => (K i)ᴴ) * kraus K)) :
    ∃ i, (∀ j, j = i) ∧ (K i)ᴴ * K i = (Fintype.card D : ℂ)⁻¹ • (1 : Matrix D D ℂ) := by
  obtain ⟨i, _, hi⟩ := hs_singleton hK hp
  let : Unique I := ⟨⟨i⟩, hi⟩
  let H := (K i)ᴴ * K i
  let A := kraus (fun j => (K j)ᴴ) * kraus K
  have hs (X : Matrix D D ℂ) : A X = H * X * H := by
    simp only [A, H, Module.End.mul_apply, kraus_apply, Fintype.sum_unique,
      conjTranspose_conjTranspose, Matrix.mul_assoc]
    rfl
  have hs' (n : ℕ) : (A ^ n) 1 = H ^ (2 * n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, hs, Nat.mul_succ, ← pow_succ',
        ← pow_succ]
  obtain ⟨n, hn, c, _, he⟩ := ha
  obtain ⟨b, hb⟩ := scalar_of_positive_power
    (posSemidef_conjTranspose_mul_self (K i)) (Nat.mul_pos (by decide : 0 < 2) hn)
    ((hs' n).symm.trans (he 1))
  have ht := hK.1 i
  rw [hb, trace_smul, trace_one, smul_eq_mul] at ht
  exact ⟨i, hi, hb.trans (congrArg (fun z : ℂ => z • (1 : Matrix D D ℂ))
    (eq_inv_of_mul_eq_one_left ht))⟩


/-- The two reorderings, with the original factor d and a common implementing
unitary. The inverse is the adjoint in the specified Hilbert frame. -/
theorem hs_paired {K : I → Matrix D D ℂ} (hK : HSOrthonormal K)
    (hp : ProjectiveOrder (kraus K))
    (ha : ProjectiveOrder (kraus (fun i => (K i)ᴴ) * kraus K)) :
    ∃ U : RayMatrix D, (U⁻¹).val = U.valᴴ ∧
        (∃ i, (∀ j, j = i) ∧ U.val = (Real.sqrt (Fintype.card D) : ℂ) • K i) ∧
        (Fintype.card D : ℂ) • (∑ j, K j ⊗ₖ (K j)ᴴ) = U.val ⊗ₖ (U⁻¹).val ∧
        ∀ X, (Fintype.card D : ℂ) • kraus K X = U.val * X * (U⁻¹).val := by
  obtain ⟨i, hi, hgram⟩ := hs_normalized hK hp ha
  let : Unique I := ⟨⟨i⟩, hi⟩
  let c : ℂ := Real.sqrt (Fintype.card D)
  let A := c • K i
  have hc : star c = c := by simp [c]
  have hc2 : c * c = (Fintype.card D : ℂ) := by
    dsimp [c]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have hA : Aᴴ * A = 1 := by
    have hd : (Fintype.card D : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    dsimp only [A]
    rw [conjTranspose_smul, hc, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc2,
      hgram, smul_inv_smul₀ hd]
  refine ⟨⟨A, Aᴴ, mul_eq_one_comm.mp hA, hA⟩, rfl, ⟨i, hi, rfl⟩, ?_, ?_⟩
  · rw [Fintype.sum_unique]
    change _ = A ⊗ₖ Aᴴ
    dsimp only [A]
    rw [conjTranspose_smul, hc, smul_kronecker, kronecker_smul, smul_smul, hc2]
    rfl
  · intro X
    rw [kraus_apply, Fintype.sum_unique]
    change _ = A * X * Aᴴ
    dsimp only [A]
    rw [conjTranspose_smul, hc, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hc2]
    rfl

end
end Holant.Measurement
