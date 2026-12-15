import Holant.ResidualCross

/-!
# A single active sector from the unnormalized Gram matrix

At the doubled slot we use the family of realigned projected Gram
matrices. Its sum need only be invertible. This avoids computing an
explicit orthogonal projector onto the support.
-/

namespace Holant.Residual
open Matrix Measurement
open scoped ComplexOrder
noncomputable section

variable {A B I J : Type} [Fintype A]

theorem gram_drop [Fintype B] {P Q : Sq A} {X : Matrix A B ℂ}
    (h : P * (X * Xᴴ) = Q * (X * Xᴴ)) : P * X = Q * X := by
  apply sub_eq_zero.mp
  rw [← Matrix.sub_mul]
  apply trace_mul_conjTranspose_self_eq_zero_iff.mp
  rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (P - Q),
    Matrix.sub_mul, h, sub_self, Matrix.zero_mul, trace_zero]

variable [DecidableEq A] {F : I → Sq A}

theorem jointRanges_of_unit_span {X : Sq A} (hx : X ∈ Submodule.span ℂ (Set.range F))
    (hu : IsUnit X) : JointRanges F := by
  let L := ⨆ i, LinearMap.range (F i).mulVecLin
  apply eq_top_iff.mpr
  intro u _
  let v := X⁻¹ *ᵥ u
  have hh : ∀ M ∈ Submodule.span ℂ (Set.range F), M *ᵥ v ∈ L := by
    intro M h
    induction h using Submodule.span_induction with
    | mem _ he =>
      obtain ⟨i, rfl⟩ := he
      exact Submodule.mem_iSup_of_mem i ⟨v, rfl⟩
    | zero => rw [zero_mulVec]; exact L.zero_mem
    | add M N _ _ hm hn => rw [add_mulVec]; exact L.add_mem hm hn
    | smul a M _ hm => rw [smul_mulVec]; exact L.smul_mem a hm
  simpa only [v, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu),
    one_mulVec] using hh X hx

variable [Nonempty A] [Fintype I]

theorem ReversedTrace.compare_span (h : ReversedTrace F) {X Y : Sq A}
    (hx : X ∈ Submodule.span ℂ (Set.range F)) (hy : Y ∈ Set.range F) (hu : IsUnit X) :
    ∃ c : ℂ, Y = c • X := by
  have hr := jointRanges_of_unit_span hx hu
  by_cases h0 : Y = 0
  · exact ⟨0, by rw [h0, zero_smul]⟩
  obtain ⟨i, rfl⟩ := hy
  have hspan : Submodule.span ℂ (Set.range F) ≤ Submodule.span ℂ {F i} := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    obtain ⟨c, hc⟩ := (h.proportional hr h0).2 j
    exact Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan hx)
  have hc' : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact hu.ne_zero hc.symm
  exact ⟨c⁻¹, by rw [← hc, inv_smul_smul₀ hc']⟩

omit [Fintype I] [DecidableEq A] [Nonempty A] in
theorem fixes_of_scalar [Fintype B] {P : Sq A} {X : Matrix A B ℂ}
    (hp : P * P = P) (hn : P * X ≠ 0) {c : ℂ} (hc : P * X = c • X) : P * X = X := by
  have he : c • (P * X) = (1 : ℂ) • (P * X) := by
    rw [← Matrix.mul_smul, ← hc, ← Matrix.mul_assoc, hp, one_smul]
  rw [hc, smul_left_injective ℂ hn he, one_smul]

variable [Fintype B] {X : Matrix (A × A) B ℂ} {P : J → Sq (A × A)}
  {G : I → Sq (A × A)}

theorem fixes_projected_gram (h : ReversedTrace G) {Q : Sq (A × A)}
    (hx : realigned (X * Xᴴ) ∈ Submodule.span ℂ (Set.range G))
    (hu : IsUnit (realigned (X * Xᴴ))) (hq : Q * Q = Q)
    (hy : realigned (Q * (X * Xᴴ)) ∈ Set.range G) (hn : Q * X ≠ 0) : Q * X = X := by
  obtain ⟨c, hc⟩ := h.compare_span hx hy hu
  have he : Q * (X * Xᴴ) = (c • (1 : Sq (A × A))) * (X * Xᴴ) := by
    rw [Matrix.smul_mul, Matrix.one_mul]
    exact realigned_injective hc
  apply fixes_of_scalar hq hn (c := c)
  rw [gram_drop he, Matrix.smul_mul, Matrix.one_mul]

theorem single_doubled_sector [Fintype J] (h : ReversedTrace G)
    (hu : IsUnit (realigned (X * Xᴴ))) (hp : ∀ j, P j * P j = P j)
    (ho : ∀ i j, i ≠ j → P i * P j = 0) (hs : (∑ j, P j) * X = X)
    (hy : ∀ j, realigned (P j * (X * Xᴴ)) ∈ Set.range G) :
    ∃! j, P j * X ≠ 0 := by
  have hx : realigned (X * Xᴴ) ∈ Submodule.span ℂ (Set.range G) := by
    have hh : (∑ j, realigned (P j * (X * Xᴴ))) = realigned (X * Xᴴ) := by
      rw [← realigned_sum, ← Matrix.sum_mul, ← Matrix.mul_assoc, hs]
    rw [← hh]
    exact Submodule.sum_mem _ fun j _ => Submodule.subset_span (hy j)
  have he : ∃ j, P j * X ≠ 0 := by
    by_contra! h0
    rw [Matrix.sum_mul] at hs
    simp only [h0, Finset.sum_const_zero] at hs
    apply hu.ne_zero
    rw [← hs, Matrix.zero_mul]
    rfl
  obtain ⟨j, hj⟩ := he
  refine ⟨j, hj, fun i hi => ?_⟩
  by_contra hne
  have hfix := fixes_projected_gram h hx hu (hp j) (hy j) hj
  apply hi
  rw [← hfix, ← Matrix.mul_assoc, ho i j hne, Matrix.zero_mul]

end
end Holant.Residual
