import Holant.MeasurementContraction
import Holant.MeasurementMatrixAlgebra

/-!
# The realigned two-copy algebra

Contraction supplies the algebra law, exchange supplies its unit, and
the two partial traces give the same scalar. Thus the scalar line is
central. The optional adjoint conclusion uses a frame assumption.
-/

namespace Holant.Measurement
open Matrix
noncomputable section

variable {T I : Type} [Fintype T] [DecidableEq T]

structure PairClosure (A : Subalgebra ℂ (Sq (T × T))) : Prop where
  exchange : realigned (1 : Super T T) ∈ A
  compose : ∀ X ∈ A, ∀ Y ∈ A, contract X Y ∈ A
  trace_scalar : ∀ X ∈ A, ∃ c : ℂ, traceLast X = c • (1 : Sq T)

namespace PairClosure
variable {A : Subalgebra ℂ (Sq (T × T))} (h : PairClosure A)

def matrixSpace : Subalgebra ℂ (Super T T) where
  carrier := {P | realigned P ∈ A}
  zero_mem' := A.zero_mem
  one_mem' := h.exchange
  add_mem' hp hq := A.add_mem hp hq
  mul_mem' {P Q} hp hq := h.compose (realigned P) hp (realigned Q) hq
  algebraMap_mem' z := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact A.smul_mem h.exchange z

theorem mem {P : Super T T} : P ∈ h.matrixSpace ↔ realigned P ∈ A := Iff.rfl

include h in
theorem reverse {X : Sq (T × T)} (hx : X ∈ A) : reversePair X ∈ A := by
  rw [← exchange_reverse]
  exact A.mul_mem (A.mul_mem h.exchange hx) h.exchange

theorem adjoint (frame : ∀ X ∈ A, Xᴴ ∈ A) {P : Super T T} (hp : P ∈ h.matrixSpace) : Pᴴ ∈ h.matrixSpace := by
  rw [h.mem, realigned_adjoint]
  exact h.reverse (frame _ hp)

variable [Nonempty T]

theorem scalar_commute {P : Super T T} (hp : P ∈ h.matrixSpace) :
    scalarLine T * P = P * scalarLine T := by
  obtain ⟨c, hc⟩ := h.trace_scalar _ (h.mem.mp hp)
  obtain ⟨d, hd⟩ := h.trace_scalar _ (h.reverse (h.mem.mp hp))
  have he : c = d := by
    have hh := congrArg Matrix.trace hc
    have hh' := congrArg Matrix.trace hd
    rw [traceLast_trace, trace_smul, Matrix.trace_one, smul_eq_mul] at hh
    rw [traceLast_trace, reverse_trace, trace_smul, Matrix.trace_one, smul_eq_mul] at hh'
    exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (hh.symm.trans hh')
  subst d
  have ht (X : Sq T) : (act P X).trace = c * X.trace := by
    have hh := uncouple_trace (realigned P) X
    rwa [uncouple_realigned, hd, Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul] at hh
  have h1 : act P 1 = c • 1 := (uncouple_one (realigned P)).trans hc
  apply super_ext
  intro X
  rw [act_mul, act_mul, scalarLine_action, ht, scalarLine_action, act_smul, h1, smul_smul,
    mul_div_assoc, mul_comm c]

theorem scalar_central (frame : ∀ X ∈ A, Xᴴ ∈ A) : ScalarCentral h.matrixSpace := by
  refine ⟨fun _ hp => h.adjoint frame hp, ?_, fun _ hp => h.scalar_commute hp⟩
  rw [h.mem, realigned_scalarLine]
  exact A.smul_mem A.one_mem _

omit [Nonempty T] in
theorem spans [Fintype I] {F : I → Sq (T × T)} (hs : Spans F A) :
    Spans (fun i => uncouple (F i)) h.matrixSpace := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact h.mem.mpr (hs.mem i)
  · intro P hp
    obtain ⟨u, hu⟩ := hs.rep (h.mem.mp hp)
    apply (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
    refine ⟨u, realigned_injective ?_⟩
    simp only [realigned_sum, realigned_scale, realigned_uncouple]
    exact hu

end PairClosure
end
end Holant.Measurement
