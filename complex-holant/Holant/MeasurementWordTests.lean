import Holant.MeasurementOverlap
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# The hypotheses of the finite projective group argument

Letters range over a set F of matrices containing identity. The two
classical tests refer only to products of fixed length, with independent
choices of letters. Projection in the support test is existential
quantification over the final block. A common length can always be chosen
for three products by padding with identity.
-/

namespace Holant.Measurement
open Matrix
open scoped Pointwise
noncomputable section

variable {D : Type*} [Fintype D] [DecidableEq D]
variable {F S : Set (Matrix D D ℂ)} {A B C T : Matrix D D ℂ}

/-- Absolute-value block rank one across a split into two blocks. -/
def AbsoluteRows (T : Matrix D D ℂ) (W : Set (Matrix D D ℂ)) : Prop :=
  ∀ X ∈ W, ∀ Y ∈ W, ∀ U ∈ W, ∀ V ∈ W,
    (T * (X * U)).trace ≠ 0 → (T * (Y * U)).trace ≠ 0 →
    ‖(T * (X * U)).trace‖ * ‖(T * (Y * V)).trace‖ =
      ‖(T * (Y * U)).trace‖ * ‖(T * (X * V)).trace‖

/-- Support after forgetting the last block of letters. -/
def Supported (T : Matrix D D ℂ) (W : Set (Matrix D D ℂ)) (X Y : Matrix D D ℂ) : Prop :=
  ∃ Z ∈ W, (T * (X * Y * Z)).trace ≠ 0

def Rectangular (T : Matrix D D ℂ) (W : Set (Matrix D D ℂ)) : Prop :=
  ∀ X ∈ W, ∀ Y ∈ W, ∀ U ∈ W, ∀ V ∈ W,
    Supported T W X U → Supported T W Y U → Supported T W X V → Supported T W Y V

/-- F is the family and S is the set of testers, including identity. -/
structure WordTests (F S : Set (Matrix D D ℂ)) : Prop where
  letter : 1 ∈ F
  tester : 1 ∈ S
  separates : ∀ X ∈ Algebra.adjoin ℂ F, (∀ T ∈ S, (T * X).trace = 0) → X = 0
  absolute : ∀ T ∈ S, ∀ n : ℕ, AbsoluteRows T (F ^ n)
  rectangle : ∀ T ∈ S, ∀ n : ℕ, Rectangular T (F ^ n)

theorem product_in_algebra (ha : A ∈ Submonoid.closure F) : A ∈ Algebra.adjoin ℂ F := by
  induction ha using Submonoid.closure_induction with
  | mem _ h => exact Algebra.subset_adjoin h
  | one => exact (Algebra.adjoin ℂ F).one_mem
  | mul _ _ _ _ hx hy => exact (Algebra.adjoin ℂ F).mul_mem hx hy

theorem product_length (ha : A ∈ Submonoid.closure F) : ∃ n : ℕ, A ∈ F ^ n := by
  induction ha using Submonoid.closure_induction with
  | mem _ h => exact ⟨1, by rw [pow_one]; exact h⟩
  | one => exact ⟨0, by rw [pow_zero]; exact Set.mem_one.mpr rfl⟩
  | mul _ _ _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    exact ⟨m + n, by rw [pow_add]; exact Set.mul_mem_mul hm hn⟩

theorem length_product {n : ℕ} (ha : A ∈ F ^ n) : A ∈ Submonoid.closure F := by
  induction n generalizing A with
  | zero =>
    rw [pow_zero, Set.mem_one] at ha
    rw [ha]
    exact (Submonoid.closure F).one_mem
  | succ n ih =>
    rw [pow_succ] at ha
    obtain ⟨B, hb, C, hc, rfl⟩ := ha
    exact (Submonoid.closure F).mul_mem (ih hb) (Submonoid.subset_closure hc)

theorem common_length (h1 : 1 ∈ F) (ha : A ∈ Submonoid.closure F)
    (hb : B ∈ Submonoid.closure F) (hc : C ∈ Submonoid.closure F) :
    ∃ n : ℕ, A ∈ F ^ n ∧ B ∈ F ^ n ∧ C ∈ F ^ n := by
  obtain ⟨a, ha⟩ := product_length ha
  obtain ⟨b, hb⟩ := product_length hb
  obtain ⟨c, hc⟩ := product_length hc
  exact ⟨a + b + c, Set.pow_subset_pow_right h1 (by omega) ha,
    Set.pow_subset_pow_right h1 (by omega) hb, Set.pow_subset_pow_right h1 (by omega) hc⟩

private theorem abs_products {a b c d : ℂ} (h : ‖a‖ * ‖b‖ = ‖c‖ * ‖d‖) :
    (a * star a) * (b * star b) = (c * star c) * (d * star d) := by
  have he (z : ℂ) : z * star z = (‖z‖ : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]
    exact Complex.mul_conj z
  rw [he, he, he, he, ← mul_pow, ← mul_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul, h]

namespace WordTests
variable (h : WordTests F S)
include h

theorem overlap (ht : T ∈ S) (ha : A ∈ Submonoid.closure F) : Overlap (powerGram T A) := by
  intro i j k hi hk
  let W := Submonoid.closure F
  obtain ⟨n, hk', hi', hj'⟩ := common_length h.letter (W.pow_mem ha k)
    (W.pow_mem ha i) (W.pow_mem ha j)
  have he := h.absolute T ht n _ hk' 1 (Set.one_mem_pow h.letter) _ hi' _ hj'
  rw [← pow_add, ← pow_add, Matrix.one_mul, Matrix.one_mul, Nat.add_comm k i,
    Nat.add_comm k j] at he
  exact abs_products (he (powerGram_ne_zero.mp hk) (powerGram_ne_zero.mp hi))

/-- If a tester sees A once, rectangularity provides a nonzero continuation
of every power. The continuation may be a word of any length. -/
theorem continuation (ht : T ∈ S) (ha : A ∈ Submonoid.closure F)
    (hne : (T * A).trace ≠ 0) (k : ℕ) :
    ∃ C ∈ Submonoid.closure F, (T * (A ^ k * C)).trace ≠ 0 := by
  induction k with
  | zero => exact ⟨A, ha, by rwa [pow_zero, Matrix.one_mul]⟩
  | succ k ih =>
    obtain ⟨C, hc, htc⟩ := ih
    obtain ⟨n, hk, ha', hc'⟩ := common_length h.letter ((Submonoid.closure F).pow_mem ha k) ha hc
    have h1 : 1 ∈ F ^ n := Set.one_mem_pow h.letter
    have hu : Supported T (F ^ n) 1 1 := ⟨A, ha', by rwa [Matrix.one_mul, Matrix.one_mul]⟩
    have hv : Supported T (F ^ n) (A ^ k) 1 := ⟨C, hc', by rwa [Matrix.mul_one]⟩
    have hw : Supported T (F ^ n) 1 A := ⟨1, h1, by rwa [Matrix.one_mul, Matrix.mul_one]⟩
    obtain ⟨Z, hz, he⟩ := h.rectangle T ht n 1 h1 _ hk 1 h1 A ha' hu hv hw
    exact ⟨Z, length_product hz, by rw [pow_succ]; exact he⟩

theorem not_nilpotent (ha : A ∈ Submonoid.closure F) (hne : A ≠ 0) :
    ¬ IsNilpotent A := by
  have hex : ∃ T ∈ S, (T * A).trace ≠ 0 := by
    by_contra! hz
    exact hne (h.separates A (product_in_algebra ha) hz)
  obtain ⟨T, ht, hta⟩ := hex
  rintro ⟨k, hk⟩
  obtain ⟨C, _, hc⟩ := h.continuation ht ha hta k
  exact hc (by rw [hk, Matrix.zero_mul, Matrix.mul_zero, trace_zero])

variable [Nonempty D]

theorem scalar_of_trace (ha : A ∈ Submonoid.closure F) (hne : A.trace ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ A = c • (1 : Matrix D D ℂ) := by
  let a := (Fintype.card D : ℂ) / A.trace
  have hd : (Fintype.card D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have ha0 : a ≠ 0 := div_ne_zero hd hne
  have he : (a • A).trace = Fintype.card D := by
    rw [trace_smul, smul_eq_mul]
    exact div_mul_cancel₀ _ hne
  have hh : a • A - 1 = 0 := by
    apply h.separates _ ((Algebra.adjoin ℂ F).sub_mem
      ((Algebra.adjoin ℂ F).smul_mem (product_in_algebra ha) a) (Algebra.adjoin ℂ F).one_mem)
    intro T ht
    rw [Matrix.mul_sub, Matrix.mul_one, trace_sub]
    exact sub_eq_zero.mpr (fixed_readout he (overlap_scale (h.overlap h.tester ha) a)
      (overlap_scale (h.overlap ht ha) a))
  refine ⟨a⁻¹, inv_ne_zero ha0, ?_⟩
  exact (inv_smul_smul₀ ha0 A).symm.trans (congrArg (a⁻¹ • ·) (sub_eq_zero.mp hh))

theorem projective_order (ha : A ∈ Submonoid.closure F) (hne : A ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ ∃ c : ℂ, c ≠ 0 ∧ A ^ n = c • (1 : Matrix D D ℂ) := by
  obtain ⟨n, hn, ht⟩ := exists_nonzero_power_trace (h.not_nilpotent ha hne)
  exact ⟨n, hn, h.scalar_of_trace ((Submonoid.closure F).pow_mem ha n) ht⟩

theorem invertible (ha : A ∈ Submonoid.closure F) (hne : A ≠ 0) : IsUnit A := by
  obtain ⟨n, hn, c, hc, he⟩ := h.projective_order ha hne
  have hu : IsUnit (A ^ n) := by
    rw [he, isUnit_iff_isUnit_det, det_smul, det_one, mul_one]
    exact (isUnit_iff_ne_zero.mpr hc).pow _
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ] at hu
  exact isUnit_of_mul_isUnit_right hu

end WordTests
end
end Holant.Measurement
