import Holant.MeasurementTraceTower
import Holant.MeasurementOneInput

/-!
# Compressing an algebra of matched pairs

The second level is a subspace of physical matrices, extended by zero on
unmatched sectors. No global identity in the second level is assumed.
In any sector with its identity in the space, the bilinear trace form
descends to the corner by the usual pull and inclusion maps.
-/

namespace Holant.Measurement.Corners
open Matrix
open scoped Kronecker
noncomputable section

variable {W B I : Type} {D : B → Type}
  [Fintype W] [∀ b, Fintype (D b)] [∀ b, DecidableEq (D b)]
  (S : Corners W D)

theorem pull_into (b : B) (X : Sq (D b)) : S.pull b (S.into b X) = X := by
  change S.read b * (S.put b * X * S.read b) * S.put b = _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, S.same, Matrix.one_mul,
    Matrix.mul_assoc, S.same, Matrix.mul_one]

theorem trace_pull_mul (b : B) (X : Sq (D b)) (Y : Sq W) :
    (X * S.pull b Y).trace = (S.into b X * Y).trace := by
  change (X * (S.read b * Y * S.put b)).trace = _
  rw [← Matrix.mul_assoc, trace_mul_comm]
  simp only [into, Matrix.mul_assoc]

theorem trace_last_into (b : B) (X : Sq (D b × D b)) :
    traceLast (S.pairSpace.into b X) = S.into b (traceLast X) := by
  induction X using kron_induction with
  | zero =>
    have hz {V : Type} [Fintype V] : traceLast (0 : Sq (V × V)) = 0 := by
      ext; simp [traceLast]
    rw [into_zero, hz, hz, into_zero]
  | add X Y hx hy =>
    have ht {V : Type} [Fintype V] (L R : Sq (V × V)) :
        traceLast (L + R) = traceLast L + traceLast R := by
      ext; simp [traceLast, Finset.sum_add_distrib]
    simp only [into, Matrix.mul_add, Matrix.add_mul, ht] at hx hy ⊢
    rw [hx, hy]
  | kron X Y =>
    rw [pair_kron, traceLast_kron, into_trace, traceLast_kron, into_smul]

theorem contract_into (b : B) (X Y : Sq (D b × D b)) :
    contract (S.pairSpace.into b X) (S.pairSpace.into b Y) =
      S.pairSpace.into b (contract X Y) := by
  rw [contract, S.uncouple_into, S.uncouple_into, into_mul, S.realigned_into, contract]

theorem exchange_into [DecidableEq W] (b : B) :
    S.pairSpace.into b (realigned (1 : Super (D b) (D b))) =
      (S.into b 1 ⊗ₖ S.into b 1) * realigned (1 : Super W W) := by
  have he : S.matrixSpace.into b 1 = S.into b 1 ⊗ₖ (S.into b 1)ᵀ := by
    simp only [into, matrixSpace, Matrix.mul_one, ← mul_kronecker_mul, transpose_mul]
  rw [← S.realigned_into, he]
  have hr (x y : W × W) : realigned (1 : Super W W) x y = if x = y.swap then 1 else 0 := by
    rw [exchange_entry]
    simp [Prod.swap_eq_iff_eq_swap]
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [mul_apply]
  simp only [hr, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

variable {H : Submodule ℂ (Sq W)} {b : B}
  (hm : ∀ X ∈ H, ∀ Y ∈ H, X * Y ∈ H) (hu : S.into b 1 ∈ H)

def corner : Subalgebra ℂ (Sq (D b)) where
  carrier := {X | S.into b X ∈ H}
  zero_mem' := by change S.into b 0 ∈ H; rw [into_zero]; exact H.zero_mem
  one_mem' := hu
  add_mem' {X Y} hx hy := by
    change S.into b (X + Y) ∈ H
    simpa only [into, Matrix.mul_add, Matrix.add_mul] using H.add_mem hx hy
  mul_mem' {X Y} hx hy := by
    change S.into b (X * Y) ∈ H
    rw [← S.into_mul]
    exact hm _ hx _ hy
  algebraMap_mem' z := by
    change S.into b (algebraMap ℂ (Sq (D b)) z) ∈ H
    rw [Algebra.algebraMap_eq_smul_one, into_smul]
    exact H.smul_mem z hu

theorem mem_corner {X : Sq (D b)} : X ∈ S.corner hm hu ↔ S.into b X ∈ H := Iff.rfl

theorem pull_mem {Y : Sq W} (hy : Y ∈ H) : S.pull b Y ∈ S.corner hm hu := by
  rw [mem_corner, into_pull]
  exact hm _ (hm _ hu _ hy) _ hu

theorem corner_faithful (hf : ∀ X ∈ H, (∀ Y ∈ H, (X * Y).trace = 0) → X = 0) :
    TraceFaithful (S.corner hm hu) := by
  intro X hx hh
  apply S.into_injective b
  rw [into_zero]
  apply hf _ ((S.mem_corner hm hu).mp hx)
  intro Y hy
  rw [← S.trace_pull_mul]
  exact hh _ (S.pull_mem hm hu hy)

theorem corner_spans [Fintype I] {F : I → Sq W}
    (hs : Submodule.span ℂ (Set.range F) = H) :
    Spans (fun i => S.pull b (F i)) (S.corner hm hu) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact S.pull_mem hm hu (by rw [← hs]; exact Submodule.subset_span ⟨i, rfl⟩)
  · intro X hx
    have hh := (S.mem_corner hm hu).mp hx
    rw [← hs] at hh
    obtain ⟨u, he⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hh
    apply (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
    refine ⟨u, ?_⟩
    have hl := congrArg (S.pull b) he
    simpa only [map_sum, map_smul, pull_into] using hl

end
end Holant.Measurement.Corners
