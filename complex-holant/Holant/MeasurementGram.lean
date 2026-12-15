import Holant.Residual
import Holant.MeasurementRays

/-!
# Resolution from the nonnegative Gram test

Work on a corner with identity P. Pairwise zero or tight Gram determinants
force the normalized summands to be scalar multiples of mutually orthogonal
projections, up to repetitions. The normalization is by the two traces,
so it does not require the choice of a representative from a class.
-/

namespace Holant.Measurement
open Matrix
open scoped ComplexOrder
noncomputable section

variable {I D : Type*} [Fintype D]

/-- Every two columns with nonzero overlap give a zero two-by-two minor. -/
def GramTest (M : I → Matrix D D ℂ) : Prop :=
  let Q := fun i => (M i)ᴴ * M i
  ∀ i j, (Q i * Q j).trace = 0 ∨
    (Q i * Q i).trace * (Q j * Q j).trace = (Q i * Q j).trace ^ 2

theorem tight_of_selfadjoint {A B : Matrix D D ℂ} (ha : Aᴴ = A) (hb : Bᴴ = B)
    (hne : A ≠ 0) (h : (A * A).trace * (B * B).trace = (A * B).trace ^ 2) :
    ∃ c : ℂ, B = c • A := by
  let a := (A * A).trace
  let b := (A * B).trace
  let C := a • B - b • A
  have ha0 : a ≠ 0 := by
    intro hz
    exact hne (trace_conjTranspose_mul_self_eq_zero_iff.mp (by rw [ha]; exact hz))
  have h₁ : (C * A).trace = 0 := by
    rw [show C = a • B - b • A from rfl, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, trace_sub,
      trace_smul, trace_smul, trace_mul_comm B A]
    exact sub_eq_zero.mpr (mul_comm a b)
  have h₂ : (C * B).trace = 0 := by
    dsimp only [C, a, b]
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, trace_sub, trace_smul, trace_smul,
      smul_eq_mul, smul_eq_mul, h, sq, sub_self]
  have hz : C = 0 := by
    apply trace_mul_conjTranspose_self_eq_zero_iff.mp
    have hc : Cᴴ = (star a) • B - (star b) • A := by
      simp only [C, conjTranspose_sub, conjTranspose_smul, ha, hb]
    rw [hc, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, trace_sub, trace_smul,
      trace_smul, h₁, h₂, smul_zero, smul_zero, sub_zero]
  refine ⟨b / a, smul_right_injective (Matrix D D ℂ) ha0 ?_⟩
  dsimp only
  rw [smul_smul, mul_div_cancel₀ _ ha0]
  exact sub_eq_zero.mp hz

theorem zero_gram_product {M N : Matrix D D ℂ}
    (h : (Mᴴ * M * (Nᴴ * N)).trace = 0) : Mᴴ * M * (Nᴴ * N) = 0 := by
  have hz : M * Nᴴ = 0 := by
    apply trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
      Matrix.mul_assoc N, trace_mul_cycle]
    rw [trace_mul_comm (Nᴴ * N)]
    exact h
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc M, hz, Matrix.zero_mul, Matrix.mul_zero]

theorem GramTest.split {M : I → Matrix D D ℂ} (h : GramTest M) (i j : I) :
    (M i)ᴴ * M i * ((M j)ᴴ * M j) = 0 ∨
      ∃ c : ℂ, (M j)ᴴ * M j = c • ((M i)ᴴ * M i) := by
  by_cases hn : (M i)ᴴ * M i = 0
  · left
    rw [hn, Matrix.zero_mul]
  rcases h i j with hz | he
  · exact Or.inl (zero_gram_product hz)
  · exact Or.inr (tight_of_selfadjoint (by simp) (by simp) hn he)

theorem GramTest.commute {M : I → Matrix D D ℂ} (h : GramTest M) (i j : I) :
    Commute ((M i)ᴴ * M i) ((M j)ᴴ * M j) := by
  rcases h.split i j with hz | ⟨c, hc⟩
  · have hh := congrArg Matrix.conjTranspose hz
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] at hh
    exact hz.trans hh.symm
  · rw [hc]
    exact (Commute.refl _).smul_right c

/-- The gate formula, also defined when T vanishes. -/
def normalize (T : Matrix D D ℂ) : Matrix D D ℂ :=
  (T.trace / (T * T).trace) • T

structure Projection (P : Matrix D D ℂ) : Prop where
  hermitian : Pᴴ = P
  idem : P * P = P

variable [Fintype I]

structure Cover (T : I → Matrix D D ℂ) (P : Matrix D D ℂ) : Prop where
  selfadjoint : ∀ i, (T i)ᴴ = T i
  supported : ∀ i, T i * P = T i
  sum : ∑ i, T i = P
  split : ∀ i j, T i * T j = 0 ∨ ∃ c : ℂ, T j = c • T i

namespace Cover
variable {T : I → Matrix D D ℂ} {P : Matrix D D ℂ} (h : Cover T P)
include h

theorem quasi_idem (i : I) : ∃ c : ℂ, T i = c • (T i * T i) := by
  have hm (j : I) : ∃ c : ℂ, T i * T j = c • (T i * T i) := by
    rcases h.split i j with hz | ⟨c, hc⟩
    · exact ⟨0, hz.trans (zero_smul _ _).symm⟩
    · exact ⟨c, by rw [hc, Matrix.mul_smul]⟩
  choose c hc using hm
  refine ⟨∑ j, c j, ?_⟩
  rw [Finset.sum_smul]
  calc
    T i = T i * P := (h.supported i).symm
    _ = ∑ j, T i * T j := by rw [← h.sum, Matrix.mul_sum]
    _ = _ := Finset.sum_congr rfl fun j _ => hc j

theorem acts (i : I) : normalize (T i) * T i = T i := by
  unfold normalize
  rw [Matrix.smul_mul]
  by_cases hz : T i = 0
  · simp [hz]
  have ht : (T i * T i).trace ≠ 0 := by
    intro he
    exact hz (trace_conjTranspose_mul_self_eq_zero_iff.mp (by rw [h.selfadjoint]; exact he))
  obtain ⟨c, hc⟩ := h.quasi_idem i
  have he := congrArg Matrix.trace hc
  rw [trace_smul, smul_eq_mul] at he
  rw [he, mul_div_cancel_right₀ _ ht]
  exact hc.symm

theorem projection (i : I) : Projection (normalize (T i)) := by
  constructor
  · unfold normalize
    rw [conjTranspose_smul, star_div₀, ← trace_conjTranspose, ← trace_conjTranspose,
      conjTranspose_mul, h.selfadjoint]
  · have he := h.acts i
    unfold normalize at he ⊢
    rw [Matrix.mul_smul, he]

theorem supported_normalize (i : I) : normalize (T i) * P = normalize (T i) := by
  rw [normalize, Matrix.smul_mul, h.supported]


theorem acts_or_zero (i j : I) :
    normalize (T i) * T j = 0 ∨ normalize (T i) * T j = T j := by
  rcases h.split i j with hz | ⟨c, hc⟩
  · left
    rw [normalize, Matrix.smul_mul, hz, smul_zero]
  · right
    rw [hc, Matrix.mul_smul, h.acts]

theorem orthogonal (i j : I) (hne : normalize (T i) ≠ normalize (T j)) :
    normalize (T i) * normalize (T j) = 0 := by
  rcases h.acts_or_zero i j with hz | he
  · conv_lhs => rhs; unfold normalize
    rw [Matrix.mul_smul, hz, smul_zero]
  · have hij : normalize (T i) * normalize (T j) = normalize (T j) := by
      conv_lhs => rhs; unfold normalize
      rw [Matrix.mul_smul, he]
      rfl
    rcases h.acts_or_zero j i with hz | he'
    · have hji : normalize (T j) * normalize (T i) = 0 := by
        conv_lhs => rhs; unfold normalize
        rw [Matrix.mul_smul, hz, smul_zero]
      have hh := congrArg Matrix.conjTranspose hji
      simpa only [conjTranspose_mul, (h.projection i).hermitian,
        (h.projection j).hermitian, conjTranspose_zero] using hh
    · have hji : normalize (T j) * normalize (T i) = normalize (T i) := by
        conv_lhs => rhs; unfold normalize
        rw [Matrix.mul_smul, he']
        rfl
      have hh := congrArg Matrix.conjTranspose hji
      rw [conjTranspose_mul, (h.projection i).hermitian, (h.projection j).hermitian] at hh
      exact False.elim (hne (hh.symm.trans hij))

theorem scalar_multiple (i : I) : ∃ c : ℂ, T i = c • normalize (T i) := by
  by_cases hz : T i = 0
  · exact ⟨0, hz.trans (zero_smul _ _).symm⟩
  let c := (T i).trace / (T i * T i).trace
  have hc : c ≠ 0 := by
    intro he
    have hh := h.acts i
    change (c • T i) * T i = T i at hh
    rw [he, zero_smul, Matrix.zero_mul] at hh
    exact hz hh.symm
  exact ⟨c⁻¹, (inv_smul_smul₀ hc _).symm⟩

theorem sum_distinct [DecidableEq (Matrix D D ℂ)] :
    ∑ A ∈ Finset.univ.image (fun i => normalize (T i)), A = P := by
  let S := Finset.univ.image (fun i => normalize (T i))
  have hs : (∑ A ∈ S, A) * P = ∑ A ∈ S, A := by
    rw [Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro A hA
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
    exact h.supported_normalize i
  have hs' (i : I) : (∑ A ∈ S, A) * T i = T i := by
    rw [Matrix.sum_mul, Finset.sum_eq_single (normalize (T i))]
    · exact h.acts i
    · intro A hA hne
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨c, hc⟩ := h.scalar_multiple i
      rw [hc, Matrix.mul_smul, h.orthogonal j i hne, smul_zero]
    · exact fun hn => False.elim (hn (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  exact hs.symm.trans (by rw [← h.sum, Matrix.mul_sum]; exact Finset.sum_congr rfl fun i _ => hs' i)

end Cover
end
end Holant.Measurement
