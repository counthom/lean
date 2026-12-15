import Holant.MeasurementPairOperations
import Holant.MeasurementProjection

/-!
# Rank-one resolutions on support

Keep the ambient space for the algebraic identities. The sum of the lines
is an idempotent and need not be the identity. A weighted sum over repeated
labels recovers the sum over distinct lines, with an arbitrary accompanying
matrix for each distinct line.
-/

namespace Holant.Measurement
open Matrix
open scoped Kronecker ComplexOrder
noncomputable section

variable {G D I B : Type} [Fintype D]
  {P : G → Sq D} {F : I → Sq D}

/-- The nonzero entries of F are the values of P. -/
structure Presents (F : I → Sq D) (P : G → Sq D) : Prop where
  valid : ∀ i, F i = 0 ∨ ∃ g, F i = P g
  full : ∀ g, ∃ i, F i = P g

structure PartialResolution (P : G → Sq D) : Prop where
  idempotent : ∀ g, IsIdempotentElem (P g)
  disjoint : ∀ g t, g ≠ t → P g * P t = 0
  trace_one : ∀ g, (P g).trace = 1

namespace PartialResolution
variable (h : PartialResolution P)
include h

theorem nonzero (g : G) : P g ≠ 0 := by
  intro hz
  have ht := h.trace_one g
  rw [hz, trace_zero] at ht
  exact zero_ne_one ht

theorem injective : Function.Injective P := by
  intro g t he
  by_contra hn
  have hr := h.disjoint g t hn
  rw [he, (h.idempotent t).eq] at hr
  exact h.nonzero t hr

section
variable [Fintype G]

theorem left (g : G) : (∑ t, P t) * P g = P g := by
  rw [Matrix.sum_mul, Finset.sum_eq_single g]
  · exact h.idempotent g
  · exact fun t _ ht => h.disjoint t g ht
  · simp

theorem right (g : G) : P g * (∑ t, P t) = P g := by
  rw [Matrix.mul_sum, Finset.sum_eq_single g]
  · exact h.idempotent g
  · exact fun t _ ht => h.disjoint g t (Ne.symm ht)
  · simp

theorem supported : IsIdempotentElem (∑ g, P g) := by
  change (∑ g, P g) * (∑ g, P g) = _
  rw [Matrix.mul_sum]
  simp only [h.left]

theorem support_ne_zero [Nonempty G] : ∑ g, P g ≠ 0 := by
  intro hz
  obtain ⟨g⟩ := ‹Nonempty G›
  exact h.nonzero g (by rw [← h.left g, hz, Matrix.zero_mul])

theorem restrict [Fintype B] [DecidableEq B] {E : Matrix D B ℂ} {R : Matrix B D ℂ}
    (hs : E * R = ∑ g, P g) (ht : R * E = 1) :
    Resolution (fun g => R * P g * E) := by
  have hm (g t : G) : R * P g * E * (R * P t * E) = R * (P g * P t) * E := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (R * P g) E R,
      hs, Matrix.mul_assoc R (P g), h.right, Matrix.mul_assoc R]
  have hi (g : G) : IsIdempotentElem (R * P g * E) := by
    change R * P g * E * (R * P g * E) = _
    rw [hm, (h.idempotent g).eq]
  refine ⟨hi, ?_, ?_, fun g => rank_one_of_idempotent (hi g) ?_⟩
  · intro g t hn
    rw [hm, h.disjoint g t hn, Matrix.mul_zero, Matrix.zero_mul]
  · rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← hs, ← Matrix.mul_assoc, ht, Matrix.one_mul, ht]
  · rw [trace_mul_comm, ← Matrix.mul_assoc, hs, h.left, h.trace_one]

end

variable [Fintype I]

theorem multiplicity_ne_zero (ha : Presents F P) (g : G) :
    (∑ j, (P g * F j).trace) ≠ 0 := by
  obtain ⟨j, hj⟩ := ha.full g
  apply ne_of_gt
  apply Finset.sum_pos'
  · intro i _
    rcases ha.valid i with he|⟨t, he⟩
    · rw [he, Matrix.mul_zero, trace_zero]
    · rw [he]
      by_cases hg : g = t
      · subst t
        rw [(h.idempotent g).eq, h.trace_one]
        exact zero_le_one
      · rw [h.disjoint _ _ hg, trace_zero]
  · refine ⟨j, Finset.mem_univ _, ?_⟩
    rw [hj, (h.idempotent g).eq, h.trace_one]
    exact zero_lt_one

theorem average [Fintype G] (ha : Presents F P) (V : I → Sq B) (Q : G → Sq B)
    (hv : ∀ i g, F i = P g → V i = Q g) :
    (∑ i, (∑ j, (F i * F j).trace)⁻¹ • V i) = ∑ g, Q g := by
  let T (g : G) := (∑ j, (P g * F j).trace)⁻¹ • Q g
  have he (i : I) : (∑ j, (F i * F j).trace)⁻¹ • V i =
      ∑ g, (P g * F i).trace • T g := by
    rcases ha.valid i with hz|⟨r, hr⟩
    · simp [hz]
    rw [hv i r hr, hr, Finset.sum_eq_single r]
    · rw [(h.idempotent r).eq, h.trace_one, one_smul]
    · intro t _ hn
      rw [h.disjoint _ _ hn, trace_zero, zero_smul]
    · simp
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  rw [← Finset.sum_smul]
  exact smul_inv_smul₀ (h.multiplicity_ne_zero ha g) _

end PartialResolution
end
end Holant.Measurement
