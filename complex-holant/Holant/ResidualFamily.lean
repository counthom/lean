import Holant.ResidualTrace
import Holant.ResidualPolynomial

/-!
# Families with identified labels

The map σ specifies which summands to use. It need not be injective or surjective.
The controls always concern every original index. The test for product families is
the case σ(i) = (i,i), and uses reversed pairs of independent original indices.
-/

namespace Holant.Residual
open Matrix Polynomial

variable {α I J : Type*} {V : α → Type*} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
  [Fintype J]

/-- Summation allowing repeated and omitted members. -/
noncomputable def selectedSum (σ : J → I) (T : I → Blocks V) : Blocks V :=
  fun a => ∑ j, T (σ j) a

def FullSum (σ : J → I) (T : I → Blocks V) : Prop :=
  ∀ a, IsUnit (selectedSum σ T a)

/-- Right normalization by the selected sum. -/
noncomputable def normalize (σ : J → I) (T : I → Blocks V) : I → Blocks V :=
  fun i a => T i a * (selectedSum σ T a)⁻¹

/-- Homogeneous replacement for right normalization. -/
noncomputable def byAdjugate (σ : J → I) (T : I → Blocks V) : I → Blocks V :=
  fun i a => T i a * (selectedSum σ T a).adjugate

/-- Both assertions (*) of Lemma 13.4. -/
def Controls (σ : J → I) (T : I → Blocks V) : Prop :=
  FullSum σ T → ∀ a i,
    (∀ j, TraceLaw (normalize σ T i a) (normalize σ T j a)) ∧
    (normalize σ T i a).charpoly =
      (X - C ((normalize σ T i a).trace / Fintype.card (V a))) ^ Fintype.card (V a)

/-- The normalized family spans the identity, even when some indices were omitted. -/
theorem FullSum.normalized_sum {σ : J → I} {T : I → Blocks V} (h : FullSum σ T) :
    (∑ j, normalize σ T (σ j)) = 1 := by
  funext a
  rw [Finset.sum_apply]
  simp only [normalize, ← Matrix.sum_mul]
  exact Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (h a))

theorem FullSum.normalized_spans_one {σ : J → I} {T : I → Blocks V} (h : FullSum σ T) :
    1 ∈ Submodule.span ℂ (Set.range (normalize σ T)) := by
  rw [← h.normalized_sum]
  exact Submodule.sum_mem _ fun j _ => Submodule.subset_span (Set.mem_range_self _)

theorem FullSum.adjugate_scale {σ : J → I} {T : I → Blocks V} (h : FullSum σ T)
    (i : I) (a : α) : byAdjugate σ T i a =
      (selectedSum σ T a).det • normalize σ T i a := by
  let B := selectedSum σ T a
  have he : B.adjugate = B.det • B⁻¹ := by
    apply (h a).mul_right_inj.mp
    rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_nonsing_inv _
      ((isUnit_iff_isUnit_det _).mp (h a))]
  change T i a * B.adjugate = B.det • (T i a * B⁻¹)
  rw [he, Matrix.mul_smul]

variable [∀ a, Nonempty (V a)]

theorem controls_iff_adjugate {σ : J → I} {T : I → Blocks V} :
    Controls σ T ↔ (FullSum σ T → ∀ a i,
      (∀ j, traceDefect (byAdjugate σ T i a) (byAdjugate σ T j a) = 0) ∧
      powerDefect (byAdjugate σ T i a) = 0) := by
  unfold Controls
  apply forall_congr'
  intro h
  apply forall_congr'
  intro a
  apply forall_congr'
  intro i
  have hd : (Fintype.card (V a) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hu : (selectedSum σ T a).det ≠ 0 := ((isUnit_iff_isUnit_det _).mp (h a)).ne_zero
  simp only [h.adjugate_scale, traceDefect_smul, powerDefect_smul, mul_eq_zero,
    smul_eq_zero, hu, pow_ne_zero _ hu, false_or, traceDefect_eq_zero_iff hd,
    powerDefect_eq_zero_iff hd, TraceLaw]

variable [Fintype α] [DecidableEq α]

/-- Algebra after adjoining the individual sector identities. -/
noncomputable def sectorAlgebra (T : I → Blocks V) : Subalgebra ℂ (Blocks V) :=
  Algebra.adjoin ℂ (Set.range T ∪ Set.range (sector V))

/-- The trace rank bound on the generated normalized algebra suffices. -/
theorem controls_of_rank {σ : J → I} {T : I → Blocks V}
    (hr : FullSum σ T → TraceRankBound (sectorAlgebra (normalize σ T))) :
    Controls σ T := by
  intro h a i
  have he (b) : sector V b ∈ sectorAlgebra (normalize σ T) :=
    Algebra.subset_adjoin (Or.inr (Set.mem_range_self _))
  have hn (j) : normalize σ T j ∈ sectorAlgebra (normalize σ T) :=
    Algebra.subset_adjoin (Or.inl (Set.mem_range_self _))
  exact ⟨fun j => (hr h).traceLaw he a (hn i) (hn j), (hr h).charpoly he a (hn i)⟩

end Holant.Residual
