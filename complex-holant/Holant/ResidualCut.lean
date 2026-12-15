import Holant.ResidualControl
import Mathlib.RingTheory.Valuation.Integral

/-!
# Selecting a single label at a cut

The sum of a lifted family reduces to the identity, with the given label
identifications. The characteristic-polynomial consequence of the residual
controls then forces a summand invertible after reduction in each sector. The
witness is allowed to depend on the sector. Its characteristic roots are units
for a valuation compatible with the reduction.
-/

namespace Holant.Residual
open Matrix Polynomial

variable {V O k : Type*} [Fintype V] [DecidableEq V] [CommRing O] [Field k]

theorem isUnit_of_defect_trace {M : Matrix V V k} (hd : (Fintype.card V : k) ≠ 0)
    (hp : powerDefect M = 0) (ht : M.trace ≠ 0) : IsUnit M := by
  have hc := (powerDefect_eq_zero_iff hd M).mp hp
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_eq_sign_charpoly_coeff,
    coeff_zero_eq_eval_zero, hc, eval_pow, eval_sub, eval_X, eval_C, zero_sub]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (pow_ne_zero _ (neg_ne_zero.mpr (div_ne_zero ht hd)))

theorem exists_unit_summand {J : Type*} [Fintype J] {T : J → Matrix V V k}
    (hd : (Fintype.card V : k) ≠ 0) (hs : ∑ j, T j = 1)
    (hp : ∀ j, powerDefect (T j) = 0) : ∃ j, IsUnit (T j) := by
  have ht : ∑ j, (T j).trace ≠ 0 := by
    rw [← trace_sum, hs, trace_one]
    exact hd
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  exact ⟨j, isUnit_of_defect_trace hd (hp j) hj⟩

theorem isUnit_of_reduction {ι : O →+* ℂ} (hi : Function.Injective ι)
    {ρ : O →+* k} {A : Matrix V V O} (h : IsUnit (ρ.mapMatrix A)) :
    IsUnit (ι.mapMatrix A) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← RingHom.map_det] at h ⊢
  intro hz
  have he : A.det = 0 := hi (hz.trans (map_zero ι).symm)
  exact h (he ▸ map_zero ρ)

/-- Transfer through the integral ring using the polynomial defect. This does
not require adjoining division by the dimension or computing an integral inverse. -/
theorem reduced_powerDefect {ι : O →+* ℂ} (hi : Function.Injective ι)
    {ρ : O →+* k} {A B : Matrix V V O} (hb : ρ.mapMatrix B = 1)
    (hp : powerDefect (ι.mapMatrix A * (ι.mapMatrix B).adjugate) = 0) :
    powerDefect (ρ.mapMatrix A) = 0 := by
  have he : powerDefect (A * B.adjugate) = 0 := by
    have hz : ι.mapMatrix (powerDefect (A * B.adjugate)) = 0 := by
      rwa [map_powerDefect, map_mul, RingHom.map_adjugate]
    ext i j
    apply hi
    rw [Matrix.zero_apply, map_zero]
    exact congrArg (fun M => M i j) hz
  have hh := congrArg ρ.mapMatrix he
  rwa [map_powerDefect, map_mul, RingHom.map_adjugate, hb, adjugate_one, Matrix.mul_one,
    map_zero] at hh

section Blocks
variable {α I J : Type*} {D : α → Type*} [∀ a, Fintype (D a)]
  [∀ a, DecidableEq (D a)] [Fintype J]

/-- Lifted blocks prior to the numerical change of coordinates. -/
abbrev Lifted (O : Type*) (D : α → Type*) := ∀ a, Matrix (D a) (D a) O

def complexFamily (ι : O →+* ℂ) (T : I → Lifted O D) : I → Blocks D :=
  fun i a => ι.mapMatrix (T i a)

def ReducesToOne (ρ : O →+* k) (σ : J → I) (T : I → Lifted O D) : Prop :=
  ∀ a, ρ.mapMatrix (∑ j, T (σ j) a) = 1

variable {ι : O →+* ℂ} {ρ : O →+* k} {σ : J → I} {T : I → Lifted O D}

theorem ReducesToOne.fullSum (h : ReducesToOne ρ σ T) (hi : Function.Injective ι) :
    FullSum σ (complexFamily ι T) := by
  intro a
  have hu : IsUnit (ρ.mapMatrix (∑ j, T (σ j) a)) := by rw [h a]; exact isUnit_one
  have hv := isUnit_of_reduction hi hu
  rw [map_sum] at hv
  exact hv

/-- All indices, even those not used in the selected sum, satisfy the reduced
characteristic-polynomial identity with the original dimension. -/
theorem ReducesToOne.defect [∀ a, Nonempty (D a)]
    (h : ReducesToOne ρ σ T) (hi : Function.Injective ι)
    (hc : Controls σ (complexFamily ι T)) (a : α) (i : I) :
    powerDefect (ρ.mapMatrix (T i a)) = 0 := by
  have hp := (controls_iff_adjugate.mp hc (h.fullSum hi) a i).2
  apply reduced_powerDefect hi (h a)
  rw [map_sum]
  exact hp

theorem unit_at_cut [∀ a, Nonempty (D a)]
    (hi : Function.Injective ι) (h : ReducesToOne ρ σ T)
    (hc : Controls σ (complexFamily ι T)) (a : α) (hd : (Fintype.card (D a) : k) ≠ 0) :
    ∃ j, IsUnit (ρ.mapMatrix (T (σ j) a)) := by
  apply exists_unit_summand hd
  · rw [← map_sum]
    exact h a
  · exact fun j => h.defect hi hc a (σ j)

end Blocks

section Valuation
variable {L Γ₀ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀]
  {v : Valuation L Γ₀} [Algebra O L] {ρ : O →+* k}

/-- Every characteristic root in the chosen valued extension has valuation one
in multiplicative notation. -/
def UnitRoots (v : Valuation L Γ₀) (M : Matrix V V L) : Prop :=
  ∀ x : L, M.charpoly.IsRoot x → v x = 1

theorem UnitRoots.isUnit {M : Matrix V V L} (h : UnitRoots v M) : IsUnit M := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_eq_sign_charpoly_coeff,
    coeff_zero_eq_eval_zero]
  apply mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  intro hz
  have he := h 0 hz
  rw [map_zero] at he
  exact zero_ne_one he

/-- A root is integral by monicity. A root of strictly smaller valuation would
give a zero root after reduction, contradicting invertibility. Only the equality
of characteristic polynomials is needed from the changed coordinates. -/
theorem unitRoots_of_reduction (hv : v.Integers O)
    (hρ : ∀ x, v (algebraMap O L x) < 1 → ρ x = 0)
    {A : Matrix V V O} {M : Matrix V V L} (hu : IsUnit (ρ.mapMatrix A))
    (hc : M.charpoly = A.charpoly.map (algebraMap O L)) : UnitRoots v M := by
  intro x hx
  unfold Polynomial.IsRoot at hx
  rw [hc] at hx
  have hint : IsIntegral O x :=
    ⟨A.charpoly, A.charpoly_monic, by rwa [← Polynomial.eval_map]⟩
  have hle := hv.isIntegral_iff_v_le_one.mp hint
  apply le_antisymm hle
  by_contra! hlt
  obtain ⟨y, rfl⟩ := hv.exists_of_le_one hle
  have hy : A.charpoly.eval y = 0 := by
    apply hv.hom_inj
    rw [map_zero, ← eval_map_apply]
    exact hx
  have hz : (ρ.mapMatrix A).charpoly.eval 0 = 0 := by
    have hh := Polynomial.eval_map_apply (p := A.charpoly) ρ y
    rw [hy, map_zero, hρ y hlt] at hh
    rw [RingHom.mapMatrix_apply, Matrix.charpoly_map, hh]
  have dne := ((isUnit_iff_isUnit_det _).mp hu).ne_zero
  apply dne
  rw [det_eq_sign_charpoly_coeff, coeff_zero_eq_eval_zero, hz, mul_zero]

/-- Selection of one assignment for each sector after the tagged change of
coordinates. No common choice across sectors is asserted. -/
theorem unit_assignment {α I J : Type*} {D : α → Type*} [∀ a, Fintype (D a)]
    [∀ a, DecidableEq (D a)] [∀ a, Nonempty (D a)] [Fintype J]
    {ι : O →+* ℂ} {σ : J → I} {T : I → Lifted O D} {Y : I → Lifted L D}
    (hi : Function.Injective ι) (h : ReducesToOne ρ σ T)
    (hc : Controls σ (complexFamily ι T))
    (hv : v.Integers O) (hρ : ∀ x, v (algebraMap O L x) < 1 → ρ x = 0)
    (hy : ∀ i a, (Y i a).charpoly = (T i a).charpoly.map (algebraMap O L))
    (a : α) (hd : (Fintype.card (D a) : k) ≠ 0) :
    ∃ j, IsUnit (ρ.mapMatrix (T (σ j) a)) ∧ IsUnit (Y (σ j) a) ∧ UnitRoots v (Y (σ j) a) := by
  obtain ⟨j, hj⟩ := unit_at_cut hi h hc a hd
  have hroot := unitRoots_of_reduction hv hρ hj (hy (σ j) a)
  exact ⟨j, hj, hroot.isUnit, hroot⟩

end Valuation
end Holant.Residual
