import Holant.MeasurementBendTrace
import Holant.MeasurementSlots

/-!
# The two-copy algebra after tracing both first factors

Multiplication on the two sides by first-factor matrix units recovers
the lifted partial trace. Conversely tracing a lifted element merely
multiplies it by the square of the first-factor dimension. This gives
the entire required span without a choice of tensor decomposition.
-/

namespace Holant.Measurement
open Matrix
open scoped Kronecker
noncomputable section

variable {D T I : Type} [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T]

theorem bend_sum {A : Type} [Fintype I] (F : I → Sq (A × A)) :
    bend (∑ i, F i) = ∑ i, bend (F i) := by
  ext
  simp only [bend, of_apply, Matrix.sum_apply]

theorem traceFirst_units (X : Sq (D × T)) :
    (1 : Sq D) ⊗ₖ traceFirst X = ∑ i : D, ∑ j : D,
      (single i j 1 ⊗ₖ (1 : Sq T)) * X * (single j i 1 ⊗ₖ 1) := by
  rw [← bend_swap_act, swapFirst_units]
  simp only [bend_sum, sum_act, bend_kron, act_kron, transpose_transpose]

omit [DecidableEq D] [Fintype T] [DecidableEq T] in
theorem traceFirstPair_kron (X Y : Sq (D × T)) :
    traceFirstPair (X ⊗ₖ Y) = traceFirst X ⊗ₖ traceFirst Y := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [traceFirstPair, traceFirst, LinearMap.coe_mk, AddHom.coe_mk, of_apply,
    kroneckerMap_apply, Finset.sum_mul]
  simp only [Finset.mul_sum]

omit [Fintype T] [DecidableEq T] in
theorem traceFirstPair_lifted (X : Sq (T × T)) :
    traceFirstPair (lifted D X) = ((Fintype.card D : ℂ) * Fintype.card D) • X := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [traceFirstPair, lifted, liftBlock, mul_assoc]

variable [Nonempty D]

theorem traceFirstPair_units (Z : Sq ((D × T) × (D × T))) :
    lifted D (traceFirstPair Z) = ∑ i : D, ∑ j : D, ∑ k : D, ∑ l : D,
      ((single i j 1 ⊗ₖ (1 : Sq T)) ⊗ₖ (single k l 1 ⊗ₖ (1 : Sq T))) *
        Z * ((single j i 1 ⊗ₖ 1) ⊗ₖ (single l k 1 ⊗ₖ 1)) := by
  induction Z using kron_induction with
  | zero => simp [← TraceEmbedding.liftPair_repr]
  | add X Y hx hy =>
    simp only [← TraceEmbedding.liftPair_repr, map_add, Matrix.add_mul, Matrix.mul_add,
      Finset.sum_add_distrib] at hx hy ⊢
    rw [hx, hy]
  | kron X Y =>
    rw [traceFirstPair_kron, lifted_kron, traceFirst_units, traceFirst_units]
    ext
    simp only [← mul_kronecker_mul, Matrix.sum_apply, kroneckerMap_apply,
      Finset.sum_mul]
    simp only [Finset.mul_sum]

def liftAlgebra (D T : Type) [Fintype D] [DecidableEq D] [Nonempty D]
    [Fintype T] [DecidableEq T] :
    Sq (T × T) →ₐ[ℂ] Sq ((D × T) × (D × T)) where
  toFun := (TraceEmbedding.liftPair D).repr
  map_zero' := map_zero _
  map_add' := map_add _
  map_mul' := (TraceEmbedding.liftPair D).mul
  map_one' := by
    rw [TraceEmbedding.liftPair_repr, ← one_kronecker_one, lifted_kron,
      one_kronecker_one, one_kronecker_one]
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, Algebra.algebraMap_eq_smul_one,
      TraceEmbedding.liftPair_repr, ← one_kronecker_one, lifted_kron,
      one_kronecker_one, one_kronecker_one]

def remaining (A : Subalgebra ℂ (Sq ((D × T) × (D × T)))) : Subalgebra ℂ (Sq (T × T)) :=
  A.comap (liftAlgebra D T)

theorem mem_remaining {A : Subalgebra ℂ (Sq ((D × T) × (D × T)))} {X : Sq (T × T)} :
    X ∈ remaining A ↔ lifted D X ∈ A := by
  change (TraceEmbedding.liftPair D).repr X ∈ A ↔ _
  rw [TraceEmbedding.liftPair_repr]

variable {A : Subalgebra ℂ (Sq ((D × T) × (D × T)))}
  (hf : ∀ X Y : Sq D, ((X ⊗ₖ (1 : Sq T)) ⊗ₖ (Y ⊗ₖ (1 : Sq T))) ∈ A)
include hf

theorem traceFirstPair_mem {Z : Sq ((D × T) × (D × T))} (hz : Z ∈ A) :
    traceFirstPair Z ∈ remaining A := by
  rw [mem_remaining, traceFirstPair_units]
  exact A.sum_mem fun _ _ => A.sum_mem fun _ _ => A.sum_mem fun _ _ =>
    A.sum_mem fun _ _ => A.mul_mem (A.mul_mem (hf _ _) hz) (hf _ _)

theorem spans_remaining [Fintype I] {F : I → Sq ((D × T) × (D × T))} (hs : Spans F A) :
    Spans (fun i => traceFirstPair (F i)) (remaining A) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact traceFirstPair_mem hf (hs.mem i)
  · intro X hx
    obtain ⟨u, hu⟩ := hs.rep (mem_remaining.mp hx)
    have he := congrArg traceFirstPair hu
    rw [traceFirstPair_lifted] at he
    have hn : (Fintype.card D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [← inv_smul_smul₀ (mul_ne_zero hn hn) X, ← he]
    apply Submodule.smul_mem
    rw [blend, map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end
end Holant.Measurement
