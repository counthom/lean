import Holant.ResidualReturnAlgebra
import Mathlib.LinearAlgebra.StdBasis

/-!
# Choosing a basis of a finite lattice over any valuation subring

In a dependent family of generators choose a coefficient of largest
absolute value. All the ratios to that coefficient are integral, so
the associated generator can be deleted over the valuation ring.
-/

namespace Holant.Residual.Valued
open Matrix Classical Module Submodule
noncomputable section

variable {K D : Type} [Field K] (O : ValuationSubring K)

theorem erase_dependent (s : Finset (D → K))
    (h : ¬ LinearIndependent K (fun x : s => x.val)) :
    ∃ x ∈ s, span O (↑(s.erase x) : Set (D → K)) = span O (s : Set (D → K)) := by
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨f, hf, i, hi⟩ := h
  obtain ⟨x, _, hx⟩ := Finset.univ.exists_max_image (fun x : s => O.valuation (f x))
    ⟨i, Finset.mem_univ _⟩
  choose a ha using fun y => (O.valuation_le_iff (f y) (f x)).mp (hx y (Finset.mem_univ _))
  have hn : f x ≠ 0 := by
    intro he
    exact hi (by rw [← ha i, he, mul_zero])
  have hx' : a x = 1 := Subtype.ext (mul_right_cancel₀ hn ((ha x).trans (one_mul _).symm))
  have hh : ∑ y : s, a y • y.val = 0 := by
    apply smul_right_injective (D → K) hn
    change f x • (∑ y : s, a y • y.val) = f x • (0 : D → K)
    rw [smul_zero, Finset.smul_sum]
    refine Eq.trans ?_ hf
    apply Finset.sum_congr rfl
    intro y _
    change f x • ((a y : K) • y.val) = f y • y.val
    rw [smul_smul, mul_comm, ha]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), hx', one_smul] at hh
  have he : x.val ∈ span O (↑(s.erase x.val) : Set (D → K)) := by
    have hz := eq_neg_of_add_eq_zero_left hh
    conv_rhs => rw [hz]
    apply Submodule.neg_mem
    apply Submodule.sum_mem
    intro y hy
    apply Submodule.smul_mem
    exact Submodule.subset_span (Finset.mem_erase.mpr
      ⟨fun h => (Finset.mem_erase.mp hy).1 (Subtype.ext h), y.property⟩)
  refine ⟨x.val, x.property, le_antisymm (Submodule.span_mono
    (Finset.coe_subset.mpr (Finset.erase_subset _ _))) (Submodule.span_le.mpr ?_)⟩
  intro y hy
  by_cases h : y = x.val
  · exact h.symm ▸ he
  · exact Submodule.subset_span (Finset.mem_erase.mpr ⟨h, hy⟩)

variable {O} {L : Submodule O (D → K)}

theorem independent_generators (hf : L.FG) :
    ∃ s : Finset (D → K), span O (s : Set (D → K)) = L ∧
      LinearIndependent K (fun x : s => x.val) := by
  obtain ⟨s, hs⟩ := hf
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : LinearIndependent K (fun x : s => x.val)
    · exact ⟨s, hs, h⟩
    obtain ⟨x, hx, he⟩ := erase_dependent O s h
    exact ih _ (Finset.erase_ssubset hx) (he.trans hs)

variable [Fintype D] [DecidableEq D]

theorem basis (hf : L.FG) (he : ∀ i, Pi.single i 1 ∈ L) :
    ∃ B : Matrix D D K, IsUnit B ∧ span O (Set.range B.col) = L := by
  obtain ⟨s, hs, hi⟩ := independent_generators hf
  have hr : Set.range (fun x : s => x.val) = (s : Set (D → K)) := by
    ext x; simp
  have hsp : ⊤ ≤ span K (Set.range (fun x : s => x.val)) := by
    rw [hr, ← (Pi.basisFun K D).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [Pi.basisFun_apply]
    have hh : L ≤ (span K (s : Set (D → K))).restrictScalars O :=
      hs ▸ Submodule.span_le_restrictScalars _ _ _
    exact hh (he i)
  let b := Basis.mk hi hsp
  let e := b.indexEquiv (Pi.basisFun K D)
  let B : Matrix D D K := of fun i j => (e.symm j).val i
  have hb : B.col = b.reindex e := by
    funext j
    rw [Basis.reindex_apply, Basis.mk_apply]
    rfl
  refine ⟨B, linearIndependent_cols_iff_isUnit.mp (by rw [hb]; exact (b.reindex e).linearIndependent), ?_⟩
  have hh : Set.range B.col = Set.range (fun x : s => x.val) := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨e.symm j, rfl⟩
    · rintro ⟨z, rfl⟩
      refine ⟨e z, ?_⟩
      change (e.symm (e z)).val = z.val
      rw [e.symm_apply_apply]
  rw [hh, hr, hs]

/-- Integrality of all coordinates in a lattice basis. -/
theorem coordinates {B : Matrix D D K} (hu : IsUnit B) (hb : span O (Set.range B.col) = L)
    {x : D → K} (hx : x ∈ L) (i : D) : (B⁻¹ *ᵥ x) i ∈ O := by
  rw [← hb] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    rw [← mulVec_single_one, mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hu),
      one_mulVec]
    by_cases hi : i = j
    · subst i; simp
    · simp [Pi.single_eq_of_ne hi]
  | zero => simp
  | add y z _ _ hy hz =>
    rw [mulVec_add, Pi.add_apply]
    exact O.add_mem _ _ hy hz
  | smul a y _ hy =>
    rw [mulVec_smul, Pi.smul_apply]
    exact O.mul_mem _ _ a.property hy

end
end Holant.Residual.Valued
