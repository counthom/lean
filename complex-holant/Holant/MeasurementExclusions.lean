import Holant.MeasurementExpose
import Holant.MeasurementProjective

/-!
# The finite group argument from menu hypotheses

Every classical test used by the argument on arbitrary products is obtained
by actual diagrams, followed by multiplicative reweighting on tuple labels.
Conjugation on open physical tensors is not assumed. Separating testers
are sufficient. They are automatic for a spanning family or when every
letter has an available adjoint.
-/

namespace Holant.Measurement
open Matrix
open scoped ComplexOrder Pointwise
noncomputable section

variable {I D : Type} {k : Subfield ℂ} {Γ : Menu}
variable {a : Bundle I} {b : Bundle D} {M : I → Sq D}
variable [Fintype I] [DecidableEq I] [Fintype D]

namespace Exposed

theorem gram_test (h : Exposed k Γ a b M)
    (ha : Exposed k Γ a b (fun i => (M i)ᴴ)) (hc : Copies k Γ a) (hq : NoQ k Γ) :
    GramTest M := by
  have hh := ha.mul h hc
  have he := (hh.product hh).trace
  exact hc.gram_test hq (hc.linearize he)

theorem absolute (h : Exposed k Γ a b M) (hc : Copies k Γ a) (hq : NoQ k Γ)
    (hk : ∀ z ∈ k, star z ∈ k) {T : Sq D} (ht : Has k Γ b T) :
    AbsoluteRows T (Set.range M) := by
  obtain ⟨Δ, e, hm⟩ := (hc.product hc).norm_square ((h.product h).test ht) hk
  exact (hc.keep e).absolute (hq.later e.reach) ((hc.keep e).linearize hm)

theorem rectangular (h : Exposed k Γ a b M) (hc : Copies k Γ a) (hq : NoQ k Γ)
    (hk : ∀ z ∈ k, star z ∈ k) {T : Sq D} (ht : Has k Γ b T) :
    Rectangular T (Set.range M) := by
  have hf := ((h.product h).product h).test ht
  obtain ⟨Δ, e, hm⟩ := ((hc.product hc).product hc).norm_square hf hk
  have he : Draw k Δ ((a ⊙ₕ a) ⊙ₕ a.dual.dual)
      (fun z => ((‖(T * (M z.1.1 * M z.1.2 * M z.2)).trace‖ ^ 2 : ℝ) : ℂ)) := by
    rw [Bundle.dual_dual]
    exact hm
  have hs : Draw k Δ (a ⊙ₕ a) (fun z => continuationTable T M z.1 z.2) := by
    apply Draw.without_change (Draw.applyRight (a := a.dual) he ((hc.keep e).ones false))
    intro z
    simp only [mul_one, continuationTable, of_apply]
  exact (hc.keep e).rectangular (hq.later e.reach) ((hc.keep e).linearize hs)

variable [DecidableEq D]

theorem word_tests (h : Exposed k Γ a b M) (hc : Copies k Γ a) (hq : NoQ k Γ)
    (hk : ∀ z ∈ k, star z ∈ k) (h1 : 1 ∈ Set.range M)
    (hs : ∀ X ∈ Algebra.adjoin ℂ (Set.range M),
      (∀ T, Has k Γ b T → (T * X).trace = 0) → X = 0) :
    WordTests (Set.range M) {T | Has k Γ b T} := by
  obtain ⟨i, hi⟩ := h1
  refine ⟨⟨i, hi⟩, hi ▸ h.pin hc i, hs, ?_, ?_⟩
  · intro T ht n
    obtain ⟨J, _, _, c, W, hcop, hw, hr⟩ := h.words hc ⟨i, hi⟩ n
    rw [← hr]
    exact hw.absolute hcop hq hk ht
  · intro T ht n
    obtain ⟨J, _, _, c, W, hcop, hw, hr⟩ := h.words hc ⟨i, hi⟩ n
    rw [← hr]
    exact hw.rectangular hcop hq hk ht

theorem word_tests_spanning (h : Exposed k Γ a b M) (hc : Copies k Γ a) (hq : NoQ k Γ)
    (hk : ∀ z ∈ k, star z ∈ k) (h1 : 1 ∈ Set.range M)
    (hs : Submodule.span ℂ (Set.range M) = ⊤) :
    WordTests (Set.range M) {T | Has k Γ b T} := by
  apply h.word_tests hc hq hk h1
  intro X _ ht
  have hall (Y : Sq D) (hy : Y ∈ Submodule.span ℂ (Set.range M)) : (Y * X).trace = 0 := by
    induction hy using Submodule.span_induction with
    | mem _ he =>
      obtain ⟨i, rfl⟩ := he
      exact ht _ (h.pin hc i)
    | zero => rw [Matrix.zero_mul, trace_zero]
    | add Y Z _ _ hy hz => rw [Matrix.add_mul, trace_add, hy, hz, zero_add]
    | smul a Y _ hy => rw [Matrix.smul_mul, trace_smul, hy, smul_zero]
  exact trace_conjTranspose_mul_self_eq_zero_iff.mp (hall Xᴴ (hs.symm ▸ Submodule.mem_top))

theorem word_tests_adjoint (h : Exposed k Γ a b M) (hc : Copies k Γ a) (hq : NoQ k Γ)
    (hk : ∀ z ∈ k, star z ∈ k) (h1 : 1 ∈ Set.range M)
    (ha : ∀ i, Has k Γ b (M i)ᴴ) :
    WordTests (Set.range M) {T | Has k Γ b T} := by
  have hword (Y : Sq D) (hy : Y ∈ Submonoid.closure (Set.range M)) : Has k Γ b Yᴴ := by
    induction hy using Submonoid.closure_induction with
    | mem _ he =>
      obtain ⟨i, rfl⟩ := he
      exact ha i
    | one =>
      obtain ⟨i, hi⟩ := h1
      rw [← hi]
      exact ha i
    | mul Y Z _ _ hy hz =>
      rw [conjTranspose_mul]
      exact hz.mul hy
  apply h.word_tests hc hq hk h1
  intro X hx ht
  have hall (Y : Sq D) (hy : Y ∈ (Algebra.adjoin ℂ (Set.range M)).toSubmodule) :
      (Yᴴ * X).trace = 0 := by
    rw [Algebra.adjoin_eq_span] at hy
    induction hy using Submodule.span_induction with
    | mem _ he => exact ht _ (hword _ he)
    | zero => rw [conjTranspose_zero, Matrix.zero_mul, trace_zero]
    | add Y Z _ _ hy hz =>
      rw [conjTranspose_add, Matrix.add_mul, trace_add, hy, hz, zero_add]
    | smul a Y _ hy => rw [conjTranspose_smul, Matrix.smul_mul, trace_smul, hy, smul_zero]
  exact trace_conjTranspose_mul_self_eq_zero_iff.mp (hall X hx)

/-- The finite projective group conclusion for an exposed spanning family
containing identity. Operations on the label may use its entire bundle. -/
theorem finite_rays [Nonempty D] (h : Exposed k Γ a b M) (hc : Copies k Γ a)
    (hq : NoQ k Γ) (hk : ∀ z ∈ k, star z ∈ k) (h1 : 1 ∈ Set.range M)
    (hs : Submodule.span ℂ (Set.range M) = ⊤) :
    ∃ (_ : Fintype (wordGroup (Set.range M)))
      (R : RaySystem (wordGroup (Set.range M)) D),
      (∀ g, ∃ U : RayMatrix D, U.val ∈ Set.range M ∧ ray U = ray (R.U g)) ∧
      (∀ i, M i ≠ 0 → ∃ U : RayMatrix D, U.val = M i ∧ ∃ g, ray U = ray (R.U g)) := by
  have ht := h.word_tests_spanning hc hq hk h1 hs
  have : Finite (wordGroup (Set.range M)) := ht.finite
  let : Fintype (wordGroup (Set.range M)) := Fintype.ofFinite _
  refine ⟨inferInstance, ht.raySystem hs, fun g => ?_, fun i hi => ?_⟩
  · obtain ⟨U, hu, he⟩ := ht.exhausted hs g
    exact ⟨U, hu, he.trans (ht.representative_ray g).symm⟩
  · have hm : M i ∈ Set.range M := ⟨i, rfl⟩
    obtain ⟨U, hu⟩ := ht.invertible (Submonoid.subset_closure hm) hi
    let g : wordGroup (Set.range M) := ⟨ray U, ray_mem (hu.symm ▸ hm)⟩
    exact ⟨U, hu, g, (ht.representative_ray g).symm⟩

end Exposed
end
end Holant.Measurement
