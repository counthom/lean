import Holant.MeasurementEmbedding

/-!
# Word and Gram tests in coordinates

A matrix displayed in a physical space is read through its trace
embedding. All intermediate powers and tests are physical operations.
The known spectator multiplicity divides out as a classical scalar.
-/

namespace Holant.Measurement
open Matrix
open scoped ComplexOrder Pointwise
noncomputable section

variable {W D I J : Type} [Fintype W] [Fintype D]
  {k : Subfield ℂ} {Γ Δ : Menu} {a : Bundle I} {c : Bundle J} {w : Bundle W}

def Displays (k : Subfield ℂ) (Γ : Menu) (a : Bundle I) (w : Bundle W)
    (E : TraceEmbedding D W) (M : I → Sq D) : Prop :=
  Exposed k Γ a w (fun i => E.repr (M i))

namespace Displays
variable {E : TraceEmbedding D W} {M : I → Sq D} {N : J → Sq D}

theorem keep (h : Displays k Γ a w E M) (e : Extends k Γ Δ) : Displays k Δ a w E M :=
  Exposed.keep h e

theorem product (h : Displays k Γ a w E M) (g : Displays k Γ c w E N) :
    Displays k Γ (a ⊙ₕ c) w E (fun z => M z.1 * N z.2) := by
  simp only [Displays, E.mul]
  exact Exposed.product h g

theorem trace (h : Displays k Γ a w E M) : Draw k Γ a (fun i => (M i).trace) := by
  apply Draw.without_change
    (Draw.scale _ (k.inv_mem (natCast_mem k E.copies)) (Exposed.trace h))
  exact fun i => E.normalized _

theorem test (h : Displays k Γ a w E M) {T : Sq D} (ht : Has k Γ w (E.repr T)) :
    Draw k Γ a (fun i => (T * M i).trace) := by
  apply Draw.without_change
    (Draw.scale _ (k.inv_mem (natCast_mem k E.copies)) (Exposed.test h ht))
  intro i
  simp only [← E.mul, E.normalized]

variable [Fintype I] [DecidableEq I]

theorem pin (h : Displays k Γ a w E M) (hc : Copies k Γ a) (i : I) :
    Has k Γ w (E.repr (M i)) := Exposed.pin h hc i

theorem mul {L : I → Sq D} (h : Displays k Γ a w E M) (g : Displays k Γ a w E L)
    (hc : Copies k Γ a) : Displays k Γ a w E (fun i => M i * L i) := by
  simp only [Displays, E.mul]
  exact Exposed.mul h g hc

theorem gram_test (h : Displays k Γ a w E M)
    (ha : Displays k Γ a w E (fun i => (M i)ᴴ)) (hc : Copies k Γ a) (hq : NoQ k Γ) :
    GramTest M := by
  have hh := ha.mul h hc
  exact hc.gram_test hq (hc.linearize (hh.product hh).trace)

theorem absolute (h : Displays k Γ a w E M) (hc : Copies k Γ a) (hq : NoQ k Γ)
    (hk : ∀ z ∈ k, star z ∈ k) {T : Sq D} (ht : Has k Γ w (E.repr T)) :
    AbsoluteRows T (Set.range M) := by
  obtain ⟨Δ, e, hm⟩ := (hc.product hc).norm_square ((h.product h).test ht) hk
  exact (hc.keep e).absolute (hq.later e.reach) ((hc.keep e).linearize hm)

theorem rectangular (h : Displays k Γ a w E M) (hc : Copies k Γ a) (hq : NoQ k Γ)
    (hk : ∀ z ∈ k, star z ∈ k) {T : Sq D} (ht : Has k Γ w (E.repr T)) :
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

theorem words (h : Displays k Γ a w E M) (hc : Copies k Γ a) (h1 : 1 ∈ Set.range M) (n : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (c : Bundle J) (L : J → Sq D),
      Copies k Γ c ∧ Displays k Γ c w E L ∧ Set.range L = Set.range M ^ n := by
  induction n with
  | zero =>
    obtain ⟨i, hi⟩ := h1
    have he := h.pin hc i
    rw [hi] at he
    refine ⟨Unit, inferInstance, inferInstance, Bundle.empty, fun _ => 1,
      Copies.empty hc.over, Exposed.constant he, ?_⟩
    ext X
    rw [pow_zero, Set.mem_one]
    exact ⟨fun ⟨_, hx⟩ => hx.symm, fun hx => ⟨(), hx.symm⟩⟩
  | succ n ih =>
    obtain ⟨J, _, _, c, L, hcop, hw, hr⟩ := ih
    refine ⟨J × I, inferInstance, inferInstance, c ⊙ₕ a,
      fun z => L z.1 * M z.2, hcop.product hc, hw.product h, ?_⟩
    rw [pow_succ, ← hr]
    ext X
    constructor
    · rintro ⟨⟨j, i⟩, rfl⟩
      exact Set.mul_mem_mul ⟨j, rfl⟩ ⟨i, rfl⟩
    · rintro ⟨_, ⟨j, rfl⟩, _, ⟨i, rfl⟩, rfl⟩
      exact ⟨(j, i), rfl⟩

theorem word_tests (h : Displays k Γ a w E M) (hc : Copies k Γ a) (hq : NoQ k Γ)
    (hk : ∀ z ∈ k, star z ∈ k) (h1 : 1 ∈ Set.range M)
    (hs : ∀ X ∈ Algebra.adjoin ℂ (Set.range M),
      (∀ T, Has k Γ w (E.repr T) → (T * X).trace = 0) → X = 0) :
    WordTests (Set.range M) {T | Has k Γ w (E.repr T)} := by
  obtain ⟨i, hi⟩ := h1
  refine ⟨⟨i, hi⟩, ?_, hs, ?_, ?_⟩
  · rw [Set.mem_ofPred, ← hi]
    exact h.pin hc i
  · intro T ht n
    obtain ⟨J, _, _, c, L, hcop, hw, hr⟩ := h.words hc ⟨i, hi⟩ n
    rw [← hr]
    exact hw.absolute hcop hq hk ht
  · intro T ht n
    obtain ⟨J, _, _, c, L, hcop, hw, hr⟩ := h.words hc ⟨i, hi⟩ n
    rw [← hr]
    exact hw.rectangular hcop hq hk ht

theorem word_tests_spanning (h : Displays k Γ a w E M) (hc : Copies k Γ a) (hq : NoQ k Γ)
    (hk : ∀ z ∈ k, star z ∈ k) (h1 : 1 ∈ Set.range M)
    (hs : Submodule.span ℂ (Set.range M) = ⊤) :
    WordTests (Set.range M) {T | Has k Γ w (E.repr T)} := by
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

theorem word_tests_adjoint (h : Displays k Γ a w E M) (hc : Copies k Γ a) (hq : NoQ k Γ)
    (hk : ∀ z ∈ k, star z ∈ k) (h1 : 1 ∈ Set.range M)
    (ha : ∀ i, Has k Γ w (E.repr ((M i)ᴴ))) :
    WordTests (Set.range M) {T | Has k Γ w (E.repr T)} := by
  have hword (Y : Sq D) (hy : Y ∈ Submonoid.closure (Set.range M)) :
      Has k Γ w (E.repr Yᴴ) := by
    induction hy using Submonoid.closure_induction with
    | mem _ he =>
      obtain ⟨i, rfl⟩ := he
      exact ha i
    | one =>
      obtain ⟨i, hi⟩ := h1
      rw [← hi]
      exact ha i
    | mul Y Z _ _ hy hz =>
      rw [conjTranspose_mul, E.mul]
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

end Displays
end
end Holant.Measurement
