import Holant.MeasurementGroup
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Matrix rays

The group and a choice of representatives isolate the inputs from the two
matrix-basis lemmas. Normalization at the identity, projective multiplication,
vanishing traces off the identity and the order determine trace orthogonality,
linear independence and the spanning property.
-/

namespace Holant.Measurement
open Matrix
noncomputable section

abbrev RayMatrix (D : Type*) [Fintype D] [DecidableEq D] := (Matrix D D ℂ)ˣ

def scale (D : Type*) [Fintype D] [DecidableEq D] : ℂˣ →* RayMatrix D :=
  Units.map (Matrix.scalar D).toMonoidHom

variable {D G : Type*} [Fintype D] [DecidableEq D]

theorem scale_val (z : ℂˣ) : (scale D z).val = (z : ℂ) • (1 : Matrix D D ℂ) := by
  change Matrix.scalar D (z : ℂ) = _
  rw [scalar_apply, smul_one_eq_diagonal]

theorem scale_val_mul (z : ℂˣ) (A : RayMatrix D) : (scale D z * A).val = (z : ℂ) • A.val := by
  rw [Units.val_mul, scale_val, Matrix.smul_mul, Matrix.one_mul]

theorem scale_commutes (z : ℂˣ) (A : RayMatrix D) : Commute (scale D z) A := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, scale_val, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_one]

theorem scale_injective [Nonempty D] : Function.Injective (scale D) := by
  intro z w he
  apply Units.ext
  apply (Matrix.scalar D : ℂ →+* Matrix D D ℂ).injective
  exact congrArg Units.val he

/-- An elementary commutant argument, with no choice of an orthogonal basis. -/
theorem scalar_of_commute_all [Nonempty D] {M : Matrix D D ℂ}
    (h : ∀ A, M * A = A * M) : ∃ c : ℂ, M = c • (1 : Matrix D D ℂ) := by
  obtain ⟨k⟩ := ‹Nonempty D›
  refine ⟨M k k, ?_⟩
  ext i j
  have he := congrArg (fun A => A i k) (h (Matrix.single j k (1 : ℂ)))
  change (M * Matrix.single j k (1 : ℂ)) i k = (Matrix.single j k (1 : ℂ) * M) i k at he
  rw [mul_single_apply_same, mul_one] at he
  by_cases hij : i = j
  · subst j
    rw [single_mul_apply_same, one_mul] at he
    simpa using he
  · simpa [Matrix.mul_apply, Matrix.single_apply, Ne.symm hij, hij] using he

variable [Group G] [Fintype G]

/-- A projective family of order d² with trace zero on nonidentity rays. -/
structure RaySystem (G D : Type*) [Group G] [Fintype G] [Fintype D] [DecidableEq D] where
  U : G → RayMatrix D
  one : U 1 = 1
  projective : ∀ g h, ∃ z, U g * U h = scale D z * U (g * h)
  trace_zero : ∀ g, g ≠ 1 → (U g).val.trace = 0
  size : Fintype.card G = Fintype.card D ^ 2

namespace RaySystem
variable (P : RaySystem G D)

def factor (g h : G) : ℂˣ := (P.projective g h).choose

theorem mul (g h : G) : P.U g * P.U h = scale D (P.factor g h) * P.U (g * h) :=
  (P.projective g h).choose_spec

theorem inv_product (g h : G) :
    P.U g * (P.U h)⁻¹ = scale D (P.factor (g * h⁻¹) h)⁻¹ * P.U (g * h⁻¹) := by
  apply mul_right_cancel (b := P.U h)
  rw [mul_assoc, inv_mul_cancel, mul_one, mul_assoc, P.mul, map_inv, inv_mul_cancel_left,
    inv_mul_cancel_right]

theorem trace_orthogonal {g h : G} (hne : g ≠ h) :
    ((P.U g).val * ((P.U h)⁻¹).val).trace = 0 := by
  have hgh : g * h⁻¹ ≠ 1 := fun hh => hne (mul_inv_eq_one.mp hh)
  rw [← Units.val_mul, P.inv_product, scale_val_mul, trace_smul, P.trace_zero _ hgh, smul_zero]

variable [Nonempty D]

theorem independent : LinearIndependent ℂ (fun g => (P.U g).val) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc g
  let L : G → ℂ := fun h => ((P.U h).val * ((P.U g)⁻¹).val).trace
  have hz : ∑ h, c h * L h = 0 := by
    have hh := congrArg (fun M => (M * ((P.U g)⁻¹).val).trace) hc
    simpa only [Matrix.sum_mul, trace_sum, Matrix.smul_mul, trace_smul, smul_eq_mul, L,
      Matrix.zero_mul, Matrix.trace_zero] using hh
  rw [Finset.sum_eq_single g] at hz
  · have hg : L g = (Fintype.card D : ℂ) := by
      unfold L
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, trace_one]
    rw [hg] at hz
    exact (mul_eq_zero.mp hz).resolve_right (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  · intro j _ hj
    exact mul_eq_zero_of_right _ (P.trace_orthogonal hj)
  · simp

theorem spans : Submodule.span ℂ (Set.range fun g => (P.U g).val) = ⊤ := by
  apply P.independent.span_eq_top_of_card_eq_finrank
  rw [P.size, Module.finrank_matrix, Module.finrank_self, mul_one, pow_two]

end RaySystem
end
end Holant.Measurement
