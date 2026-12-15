import Holant.MeasurementCharacters
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Rank-one character projections

The formula uses the characters, not their complex conjugates. For a representation
with the regular character these matrices are complementary rank-one idempotents.
No unitary choice of representatives is needed.
-/

namespace Holant.Measurement
open Matrix
noncomputable section

variable {G D : Type*} [Fintype G] [Fintype D] [DecidableEq D]

/-- A decomposition of identity into complementary rank-one idempotents. -/
structure Resolution (B : G → Matrix D D ℂ) : Prop where
  idempotent : ∀ s, IsIdempotentElem (B s)
  disjoint : ∀ s t, s ≠ t → B s * B t = 0
  complete : ∑ s, B s = 1
  rank : ∀ s, (B s).rank = 1

theorem rank_one_of_idempotent {M : Matrix D D ℂ} (hi : IsIdempotentElem M)
    (ht : M.trace = 1) : M.rank = 1 := by
  have hp : IsIdempotentElem (Matrix.toLin' M) := hi.map Matrix.toLinAlgEquiv'
  have he := (LinearMap.IsIdempotentElem.isProj_range _ hp).trace
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ D)] at he
  change (LinearMap.toMatrix' (Matrix.toLin' M)).trace = (M.rank : ℂ) at he
  rw [LinearMap.toMatrix'_toLin', ht] at he
  exact_mod_cast he.symm

namespace Pairing
variable [CommGroup G] (P : Pairing G) (ρ : G →* Matrix D D ℂ)

/-- Fourier projection indexed by s. -/
def project (s : G) : Matrix D D ℂ :=
  (Fintype.card G : ℂ)⁻¹ • ∑ t, P.χ s t • ρ t

theorem project_eigen (s x : G) :
    P.project ρ s * ρ x = P.χ s x⁻¹ • P.project ρ s := by
  rw [project, Matrix.smul_mul, Matrix.sum_mul, smul_comm (P.χ s x⁻¹)]
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulRight x) (fun u => P.χ s u • ρ u), Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro u _
  simp only [Equiv.coe_mulRight]
  rw [Matrix.smul_mul, smul_smul, ← P.mul_right, ← map_mul,
    mul_comm u x, inv_mul_cancel_left]

theorem project_mul [DecidableEq G] (s u : G) :
    P.project ρ s * P.project ρ u = if u = s then P.project ρ s else 0 := by
  have hd : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have he : P.project ρ u = (Fintype.card G : ℂ)⁻¹ • ∑ t, P.χ u t • ρ t := rfl
  rw [he, Matrix.mul_smul, Matrix.mul_sum]
  simp only [Matrix.mul_smul, P.project_eigen, smul_smul]
  rw [← Finset.sum_smul, P.orthogonal]
  split
  · rw [inv_smul_smul₀ hd]
  · rw [zero_smul, smul_zero]

theorem project_complete : ∑ s, P.project ρ s = 1 := by
  have hd : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [project, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  rw [Finset.sum_eq_single 1]
  · simp only [P.one_right, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      map_one, inv_smul_smul₀ hd]
  · intro t _ ht
    rw [P.column_zero ht, zero_smul]
  · simp

theorem project_trace (h1 : (ρ 1).trace = Fintype.card G)
    (h0 : ∀ t, t ≠ 1 → (ρ t).trace = 0) (s : G) : (P.project ρ s).trace = 1 := by
  have hd : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [project, trace_smul, trace_sum, Finset.sum_eq_single 1]
  · rw [P.one_right, one_smul, h1, smul_eq_mul, inv_mul_cancel₀ hd]
  · intro t _ ht
    rw [trace_smul, h0 _ ht, smul_zero]
  · simp

theorem resolution (h1 : (ρ 1).trace = Fintype.card G)
    (h0 : ∀ t, t ≠ 1 → (ρ t).trace = 0) : Resolution (P.project ρ) := by
  classical
  have hi (s) : IsIdempotentElem (P.project ρ s) := by
    unfold IsIdempotentElem
    simp only [P.project_mul, ite_true]
  refine ⟨hi, ?_, P.project_complete ρ, fun s =>
    rank_one_of_idempotent (hi s) (P.project_trace ρ h1 h0 s)⟩
  intro s t hst
  rw [P.project_mul, ite_eq_right_iff.mpr (fun he => (hst he.symm).elim)]

end Pairing
end
end Holant.Measurement
