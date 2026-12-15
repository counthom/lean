import Holant.MeasurementPairOperations

/-!
# Paired ray system with padded labels

Keep every old pair of labels. Vanishing values are harmless in the finite
group proof. Nonzero letters are units with the prescribed inverse. The paired
tensor attached to a zero letter vanishes, and all other tensors are exactly
the paired gates of a normalized ray system.
-/

namespace Holant.Measurement
open Matrix
open scoped Kronecker
noncomputable section

variable {J D B : Type} [Fintype D] [Fintype B] [DecidableEq D] [DecidableEq B]
variable {P : Sq D} {M : J → Sq D} {E : Matrix D B ℂ}

def lettersIn (E : Matrix D B ℂ) (P : Sq D) (M : J → Sq D) (t : J × J) : Sq B :=
  restrictGate E (pairEntry P M t)

def gatesIn (E : Matrix D B ℂ) (P : Sq D) (M : J → Sq D) (t : J × J) : Sq (B × B) :=
  lettersIn E P M t ⊗ₖ lettersIn E P M t.swap

theorem gateOf_nonzero [Nonempty B] (U : RayMatrix B) : gateOf U ≠ 0 := by
  intro hz
  have he : gateOf U * gateOf U⁻¹ = 1 := by
    rw [gateOf, gateOf, inv_inv, ← mul_kronecker_mul, ← Units.val_mul, ← Units.val_mul,
      mul_inv_cancel, inv_mul_cancel, Units.val_one, one_kronecker_one]
  rw [hz, Matrix.zero_mul] at he
  exact zero_ne_one he

namespace ScaledFrame
variable (h : ScaledFrame P M)
include h

omit [DecidableEq D] [DecidableEq B] in
theorem letter_span (hn : P ≠ 0) (he : Frame E) (hp : E * Eᴴ = P) :
    Submodule.span ℂ (Set.range (lettersIn E P M)) = ⊤ := by
  apply eq_top_iff.mpr
  rw [← (h.pair_corner hn).compressed_span he hp]
  apply Submodule.span_mono
  rintro _ ⟨ij, rfl⟩
  exact ⟨(ij.1.val, ij.2.val), rfl⟩

omit [DecidableEq D] in
theorem letter_identity (hn : P ≠ 0) (he : Frame E) (hp : E * Eᴴ = P) :
    1 ∈ Set.range (lettersIn E P M) := by
  obtain ⟨i⟩ := h.live hn
  refine ⟨(i.val, i.val), ?_⟩
  change restrictGate E (paired P M (i,i)) = 1
  rw [h.identity, restrictGate, ← hp, he.right, he.eq]

theorem letter_unit (hn : P ≠ 0) (he : Frame E) (hp : E * Eᴴ = P)
    (t : J × J) (ht : lettersIn E P M t ≠ 0) :
    ∃ U : RayMatrix B, U.val = lettersIn E P M t ∧ (U⁻¹).val = lettersIn E P M t.swap := by
  have hi : M t.1 ≠ 0 := by
    intro hz
    exact ht (by simp [lettersIn, pairEntry, readInverse, hz, restrictGate])
  have hj : M t.2 ≠ 0 := by
    intro hz
    exact ht (by simp [lettersIn, pairEntry, hz, restrictGate])
  let ij : Live M × Live M := (⟨t.1, hi⟩, ⟨t.2, hj⟩)
  have hc (z : Live M × Live M) := compressed_inverse he hp
    ((h.pair_corner hn).right z) (h.inverse z)
  exact ⟨⟨_, _, hc ij, hc ij.swap⟩, rfl, rfl⟩

theorem system_of_letters [Nonempty B] (hn : P ≠ 0) (he : Frame E) (hp : E * Eᴴ = P)
    {S : Set (Sq B)} (ht : WordTests (Set.range (lettersIn E P M)) S) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (R : RaySystem G B),
      Set.range (gatesIn E P M) \ {0} = Set.range (fun g => gateOf (R.U g)) := by
  let F := Set.range (lettersIn E P M)
  have hs := h.letter_span hn he hp
  have : Finite (wordGroup F) := ht.finite
  let : Fintype (wordGroup F) := Fintype.ofFinite _
  let R := ht.raySystem hs
  refine ⟨wordGroup F, inferInstance, inferInstance, R, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨⟨t, rfl⟩, hne⟩
    have hh : lettersIn E P M t ≠ 0 := by
      intro hz
      apply hne
      rw [Set.mem_singleton_iff, gatesIn, hz, zero_kronecker]
    obtain ⟨U, hu, hi⟩ := h.letter_unit hn he hp t hh
    have hf : U.val ∈ F := ⟨t, hu.symm⟩
    let g : wordGroup F := ⟨ray U, ray_mem hf⟩
    refine ⟨g, ?_⟩
    change gateOf (R.U g) = gatesIn E P M t
    rw [gatesIn, ← hu, ← hi]
    exact paired_ray (ht.representative_ray g)
  · rintro _ ⟨g, rfl⟩
    obtain ⟨U, ⟨t, ht'⟩, hg⟩ := ht.exhausted hs g
    obtain ⟨V, hv, hi⟩ := h.letter_unit hn he hp t (ht'.trans_ne U.ne_zero)
    have hVU : V = U := Units.ext (hv.trans ht')
    refine ⟨⟨t, ?_⟩, gateOf_nonzero _⟩
    change gatesIn E P M t = gateOf (R.U g)
    rw [gatesIn, ← hv, ← hi, hVU]
    exact paired_ray (hg.trans (ht.representative_ray g).symm)

end ScaledFrame
end
end Holant.Measurement
