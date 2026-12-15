import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

/-!
# Residual controls

Matrix part of Lemma 13.4 and the second consequence in Lemma 20.5.
No choices of square roots are needed. All dimensions below are arbitrary.
-/

namespace Holant.Residual
open Matrix
open scoped ComplexOrder

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

/-- Trace identity on one sector, with its dimension in the denominator. -/
def TraceLaw (X Y : Matrix V V ℂ) : Prop :=
  (X * Y).trace = X.trace * Y.trace / Fintype.card V

/-- Subtracting the mean makes a matrix orthogonal to the identity.
The same subtraction makes it orthogonal to any partner satisfying the trace law. -/
theorem TraceLaw.center {X Y : Matrix V V ℂ} (h : TraceLaw X Y) (μ : ℂ) :
    ((X - (X.trace / Fintype.card V) • (1 : Matrix V V ℂ)) *
      (Y - μ • (1 : Matrix V V ℂ))).trace = 0 := by
  have hd : (Fintype.card V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hz : (X - (X.trace / Fintype.card V) • (1 : Matrix V V ℂ)).trace = 0 := by
    rw [trace_sub, trace_smul, trace_one, smul_eq_mul, div_mul_cancel₀ _ hd, sub_self]
  unfold TraceLaw at h
  rw [Matrix.mul_sub, trace_sub, Matrix.mul_smul, Matrix.mul_one, trace_smul, hz, smul_zero,
    sub_zero, Matrix.sub_mul, trace_sub, Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul, h]
  ring

variable {W : Type*} [Fintype W]

omit [Nonempty V] in
/-- Compress a zero Hilbert–Schmidt norm back to the original space.
Here the adjoint pair need only be an adjoint pair *after* embedding. -/
theorem zero_of_lifted_adjoint {S : Matrix V W ℂ} {J : Matrix W V ℂ} (hSJ : S * J = 1)
    {X Y : Matrix V V ℂ} (hadj : (J * X * S)ᴴ = J * Y * S) (htr : (X * Y).trace = 0) :
    X = 0 := by
  have hz : J * X * S = 0 := by
    apply trace_mul_conjTranspose_self_eq_zero_iff.mp
    rw [hadj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (J * X), hSJ,
      Matrix.mul_one, Matrix.mul_assoc J X Y, trace_mul_cycle, hSJ, Matrix.one_mul]
    exact htr
  have h := congrArg (fun Z => S * Z * J) hz
  simpa only [← Matrix.mul_assoc, hSJ, Matrix.one_mul, Matrix.mul_assoc X S J, Matrix.mul_one,
    Matrix.mul_zero, Matrix.zero_mul] using h

/-- The diagonal sum B can be any full row Gram matrix. For the residual family,
S is obtained by concatenating its members, and A is a cross product. -/
theorem scalar_of_gram_trace {B A : Matrix V V ℂ} {S : Matrix V W ℂ}
    (hB : S * Sᴴ = B) (hunit : IsUnit B)
    (h : TraceLaw (A * B⁻¹) (Aᴴ * B⁻¹)) :
    A = ((A * B⁻¹).trace / Fintype.card V) • B := by
  let c := (A * B⁻¹).trace / Fintype.card V
  let J := Sᴴ * B⁻¹
  have hu := (isUnit_iff_isUnit_det B).mp hunit
  have hSJ : S * J = 1 := by rw [show J = Sᴴ * B⁻¹ from rfl, ← Matrix.mul_assoc, hB, mul_nonsing_inv _ hu]
  have hBstar : (B⁻¹)ᴴ = B⁻¹ := by
    rw [conjTranspose_nonsing_inv, ← hB, conjTranspose_mul, conjTranspose_conjTranspose]
  have hJS : (J * S)ᴴ = J * S := by
    simp only [J, conjTranspose_mul, conjTranspose_conjTranspose, hBstar, Matrix.mul_assoc]
  have hA (D : Matrix V V ℂ) : J * (D * B⁻¹) * S = J * D * Jᴴ := by
    have e : Jᴴ = B⁻¹ * S := by
      rw [show J = Sᴴ * B⁻¹ from rfl, conjTranspose_mul, hBstar, conjTranspose_conjTranspose]
    rw [e]
    simp only [Matrix.mul_assoc]
  have hstar : (J * A * Jᴴ)ᴴ = J * Aᴴ * Jᴴ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hadj : (J * (A * B⁻¹ - c • (1 : Matrix V V ℂ)) * S)ᴴ =
      J * (Aᴴ * B⁻¹ - star c • (1 : Matrix V V ℂ)) * S := by
    simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_mul,
      Matrix.smul_mul, hA, conjTranspose_sub, conjTranspose_smul, hJS, hstar]
  have hz : A * B⁻¹ - c • (1 : Matrix V V ℂ) = 0 :=
    zero_of_lifted_adjoint hSJ hadj (h.center (star c))
  calc
    A = A * B⁻¹ * B := by rw [Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one]
    _ = c • B := by rw [sub_eq_zero.mp hz, Matrix.smul_mul, Matrix.one_mul]


variable {I : Type*}

/-- The ranges of all the maps together span the sector. -/
def JointRanges (F : I → Matrix V V ℂ) : Prop :=
  (⨆ i, LinearMap.range (F i).mulVecLin) = ⊤

omit [Nonempty V] in
theorem jointRanges_of_one_mem_span {F : I → Matrix V V ℂ}
    (h : 1 ∈ Submodule.span ℂ (Set.range F)) : JointRanges F := by
  let L := ⨆ i, LinearMap.range (F i).mulVecLin
  apply eq_top_iff.mpr
  intro v _
  have aux : ∀ M ∈ Submodule.span ℂ (Set.range F), M *ᵥ v ∈ L := by
    intro M hM
    induction hM using Submodule.span_induction with
    | mem _ he =>
      obtain ⟨i, rfl⟩ := he
      exact Submodule.mem_iSup_of_mem i ⟨v, rfl⟩
    | zero => rw [zero_mulVec]; exact L.zero_mem
    | add M N _ _ hm hn => rw [add_mulVec]; exact L.add_mem hm hn
    | smul a M _ hm => rw [smul_mulVec]; exact L.smul_mem a hm
  simpa only [one_mulVec] using aux 1 h

/-- Concatenation, with a separate copy of the input space for each label. -/
def columns (F : I → Matrix V V ℂ) : Matrix V (I × V) ℂ :=
  Matrix.of fun i p => F p.1 i p.2

omit [Nonempty V] in
theorem JointRanges.injective {F : I → Matrix V V ℂ} (h : JointRanges F) :
    Function.Injective fun v => v ᵥ* columns F := by
  intro v w hvw
  have he (i : I) : v ᵥ* F i = w ᵥ* F i := funext fun j => congrFun hvw (i, j)
  have he' (u : V → ℂ) : v ⬝ᵥ u = w ⬝ᵥ u := by
    have hu : u ∈ ⨆ i, LinearMap.range (F i).mulVecLin := h.symm ▸ Submodule.mem_top
    refine Submodule.iSup_induction _ (motive := fun x => v ⬝ᵥ x = w ⬝ᵥ x) hu ?_ ?_ ?_
    · rintro i _ ⟨y, rfl⟩
      rw [mulVecLin_apply, dotProduct_mulVec, dotProduct_mulVec, he]
    · simp
    · intro a b ha hb
      rw [dotProduct_add, dotProduct_add, ha, hb]
  funext k
  simpa only [dotProduct_single, mul_one] using he' (Pi.single k 1)

variable [Fintype I]

/-- Diagonal sum with the two exposed labels identified. -/
noncomputable def gram (F : I → Matrix V V ℂ) : Matrix V V ℂ := ∑ i, F i * (F i)ᴴ

omit [Nonempty V] [DecidableEq V] in
theorem columns_mul_conjTranspose (F : I → Matrix V V ℂ) :
    columns F * (columns F)ᴴ = gram F := by
  ext i j
  simp only [gram, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, columns, of_apply,
    conjTranspose_apply]

omit [Nonempty V] in
theorem JointRanges.isUnit {F : I → Matrix V V ℂ} (h : JointRanges F) :
    IsUnit (gram F) := by
  rw [← columns_mul_conjTranspose]
  exact (PosDef.mul_conjTranspose_self (columns F) h.injective).isUnit

/-- Reversed index pairs suffice. There is no need to test four independent indices. -/
def ReversedTrace (F : I → Matrix V V ℂ) : Prop :=
  ∀ i j, TraceLaw (F i * (F j)ᴴ * (gram F)⁻¹) (F j * (F i)ᴴ * (gram F)⁻¹)

theorem ReversedTrace.cross {F : I → Matrix V V ℂ}
    (h : ReversedTrace F) (hr : JointRanges F) (i j : I) :
    ∃ c : ℂ, F i * (F j)ᴴ = c • gram F := by
  refine ⟨_, scalar_of_gram_trace (columns_mul_conjTranspose F) hr.isUnit ?_⟩
  rw [conjTranspose_mul, conjTranspose_conjTranspose]
  exact h i j

/-- The matrix conclusion shared by Lemmas 13.4 and 20.5, on a single sector. -/
theorem ReversedTrace.proportional {F : I → Matrix V V ℂ}
    (h : ReversedTrace F) (hr : JointRanges F) {i : I} (hi : F i ≠ 0) :
    IsUnit (F i) ∧ ∀ j, ∃ c : ℂ, F j = c • F i := by
  obtain ⟨a, ha⟩ := h.cross hr i i
  have hne : a ≠ 0 := by
    rintro rfl
    apply hi
    apply trace_mul_conjTranspose_self_eq_zero_iff.mp
    rw [ha, zero_smul, trace_zero]
  have hu : IsUnit (F i * (F i)ᴴ) := by
    rw [ha, isUnit_iff_isUnit_det, det_smul]
    exact ((isUnit_iff_ne_zero.mpr hne).pow _).mul ((isUnit_iff_isUnit_det _).mp hr.isUnit)
  refine ⟨isUnit_of_mul_isUnit_left hu, fun j => ?_⟩
  obtain ⟨b, hb⟩ := h.cross hr j i
  refine ⟨b / a, (isUnit_of_mul_isUnit_right hu).mul_left_inj.mp ?_⟩
  rw [hb, Matrix.smul_mul, ha, smul_smul, div_mul_cancel₀ _ hne]

theorem ReversedTrace.scalar {F : I → Matrix V V ℂ}
    (h : ReversedTrace F) (h1 : 1 ∈ Submodule.span ℂ (Set.range F)) (i : I) :
    ∃ c : ℂ, F i = c • (1 : Matrix V V ℂ) := by
  by_cases hi : F i = 0
  · exact ⟨0, by rw [hi, zero_smul]⟩
  have hp := (h.proportional (jointRanges_of_one_mem_span h1) hi).2
  have hs : Submodule.span ℂ (Set.range F) ≤ Submodule.span ℂ {F i} := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    obtain ⟨c, hc⟩ := hp j
    exact Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hs h1)
  have hne : c ≠ 0 := by rintro rfl; rw [zero_smul] at hc; exact zero_ne_one hc
  exact ⟨c⁻¹, by rw [← hc, inv_smul_smul₀ hne]⟩

end Holant.Residual
