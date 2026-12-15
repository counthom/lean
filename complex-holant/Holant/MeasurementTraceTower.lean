import Holant.MeasurementBilinearBasis
import Holant.MeasurementTwoLevels

/-!
# Nondegenerate trace through the two levels

Trace duality descends first through the spectator and then through
realignment. The latter step uses the physical exchange, which is already
in the two-copy algebra. Together these two observations remove the
second-factor frame hypothesis from the simultaneous basis lemma.
-/

namespace Holant.Measurement
open Matrix
open scoped Kronecker
noncomputable section

variable {D T : Type} [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T]

namespace PairClosure
variable {A : Subalgebra ℂ (Sq (T × T))} (h : PairClosure A)

theorem matrix_faithful (hf : TraceFaithful A) : TraceFaithful h.matrixSpace := by
  intro P hp hh
  apply realigned_injective
  change realigned P = 0
  apply hf _ (h.mem.mp hp)
  intro X hx
  have ht := hh (uncouple (reversePair X)) (h.mem.mpr (h.reverse hx))
  have he := trace_uncouple_product (realigned P) (reversePair X)
  rw [uncouple_realigned, show reversePair (reversePair X) = X from rfl] at he
  exact he.symm.trans ht

theorem trace_closure [Nonempty T] (hf : TraceFaithful A) : TraceClosure h.matrixSpace where
  faithful := h.matrix_faithful hf
  scalar_mem := by
    rw [h.mem, realigned_scalarLine]
    exact A.smul_mem A.one_mem _
  scalar_commute := fun _ hp => h.scalar_commute hp
  scalar_action := by
    intro P hp
    obtain ⟨c, hc⟩ := h.trace_scalar _ (h.mem.mp hp)
    exact ⟨c, (uncouple_one (realigned P)).trans hc⟩
  bend_mem := by
    intro P hp
    rw [h.mem, realigned_shuffle]
    exact A.mul_mem (h.mem.mp hp) h.exchange
  dual_mem := fun _ hp => h.mem.mpr (h.reverse (h.mem.mp hp))

end PairClosure

omit [DecidableEq T] in
theorem trace_lift_mul (X : Sq T) (Y : Sq (D × T)) :
    ((1 ⊗ₖ X) * Y).trace = (X * traceFirst Y).trace := by
  simp [trace, mul_apply, Fintype.sum_prod_type, traceFirst, Matrix.one_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

variable [Nonempty D]

theorem trace_lifted_mul (X : Sq (T × T)) (Y : Sq ((D × T) × (D × T))) :
    (lifted D X * Y).trace = (X * traceFirstPair Y).trace := by
  induction X using kron_induction with
  | zero => simp [← TraceEmbedding.liftPair_repr]
  | add X X' hx hx' =>
    simp only [← TraceEmbedding.liftPair_repr, map_add, Matrix.add_mul, trace_add] at hx hx' ⊢
    rw [hx, hx']
  | kron X X' =>
    induction Y using kron_induction with
    | zero => simp
    | add Y Y' hy hy' =>
      rw [Matrix.mul_add, trace_add, hy, hy', map_add, Matrix.mul_add, trace_add]
    | kron Y Y' =>
      rw [lifted_kron, traceFirstPair_kron, ← mul_kronecker_mul, ← mul_kronecker_mul,
        trace_kronecker, trace_kronecker, trace_lift_mul, trace_lift_mul]

namespace TwoLevels
variable {A : Subalgebra ℂ (Sq ((D × T) × (D × T)))} (h : TwoLevels A)
include h

theorem remaining_faithful (hf : TraceFaithful A) : TraceFaithful (remaining A) := by
  intro X hx hh
  apply (TraceEmbedding.liftPair D).injective
  rw [map_zero, TraceEmbedding.liftPair_repr]
  apply hf _ (mem_remaining.mp hx)
  intro Y hy
  rw [trace_lifted_mul]
  exact hh _ (traceFirstPair_mem h.first hy)

theorem trace_closure [Nonempty T] (hf : TraceFaithful A) :
    TraceClosure h.closure.matrixSpace := h.closure.trace_closure (h.remaining_faithful hf)

end TwoLevels

namespace Corners
variable {W B I : Type} {D T : B → Type}
  [Fintype W] [DecidableEq W] [Fintype B] [DecidableEq B] [Nonempty B]
  [∀ b, Fintype (D b)] [∀ b, DecidableEq (D b)] [∀ b, Nonempty (D b)]
  [∀ b, Fintype (T b)] [∀ b, DecidableEq (T b)] [∀ b, Nonempty (T b)]
  (S : Corners W (fun b => D b × T b))
  [Fintype I] [DecidableEq I] {k : Subfield ℂ} [IsAlgClosed k] [ConjField k] {Γ : Menu}
  {a : Bundle I} {w : Bundle W} {r : Bundle B}
  {A : ∀ b, Subalgebra ℂ (Sq ((D b × T b) × (D b × T b)))} {F : I → Sq (W × W)}

theorem bilinear_two_levels
    (ht : Exposed k Γ r w (fun b => S.into b 1)) (hx : Exposed k Γ r (w ⊙ₕ w) S.partialSwap)
    (hf : Exposed k Γ a (w ⊙ₕ w) F) (hr : Copies k Γ r) (ha : Copies k Γ a) (hq : NoQ k Γ)
    (hs : ∀ b, Spans (fun i => S.pairSpace.pull b (F i)) (A b)) (hl : ∀ b, TwoLevels (A b))
    (hf' : ∀ b, TraceFaithful (A b)) :
    ∃ (Δ : Menu) (H : B → Type) (_ : ∀ b, Group (H b)) (_ : ∀ b, Fintype (H b))
      (Q : ∀ b, RaySystem (H b) (T b)) (J : Type) (_ : Fintype J) (_ : DecidableEq J)
      (q : Bundle J) (Y : J → Sq (W × W)),
      Extends k Γ Δ ∧ (∀ b, ∀ g h : H b, g * h = h * g) ∧ Copies k Δ q ∧
      Exposed k Δ q (w ⊙ₕ w) Y ∧
      ∀ b, Presents (fun i => S.matchPair b * Y i) (S.rightPair Q b) :=
  S.bilinear_basis (S.display_matrix_space ht hx hf hr ha) ht hx hr ha hq
    (fun b => (hl b).spans (hs b)) (fun b => (hl b).trace_closure (hf' b))

end Corners
end
end Holant.Measurement
