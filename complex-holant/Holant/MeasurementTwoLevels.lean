import Holant.MeasurementSmallAlgebra
import Holant.MeasurementTraceSpanPair
import Holant.MeasurementTraceOperation

/-!
# The hypotheses on two exposed levels

Full exchange on the sector gives exchange on the second factors after
removing the exchange of first factors. The resulting algebra inherits
composition and the scalar partial traces. The optional statement about
orthogonal projections uses a frame on the remaining second factors.
-/

namespace Holant.Measurement
open Matrix
open scoped Kronecker
noncomputable section

variable {D T : Type} [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T]

structure TwoLevels (A : Subalgebra ℂ (Sq ((D × T) × (D × T)))) : Prop where
  first : ∀ X Y : Sq D, ((X ⊗ₖ (1 : Sq T)) ⊗ₖ (Y ⊗ₖ (1 : Sq T))) ∈ A
  exchange : realigned (1 : Super (D × T) (D × T)) ∈ A
  compose : ∀ X ∈ A, ∀ Y ∈ A, contract X Y ∈ A
  trace_first : ∀ X ∈ A, ∃ Y : Sq D, traceLast X = Y ⊗ₖ (1 : Sq T)

namespace TwoLevels
variable {A : Subalgebra ℂ (Sq ((D × T) × (D × T)))} (h : TwoLevels A)
include h

theorem swap_mem : swapFirst D T ∈ A := by
  rw [swapFirst_units]
  exact A.sum_mem fun _ _ => A.sum_mem fun _ _ => h.first _ _

variable [Nonempty D]

theorem remaining_exchange : realigned (1 : Super T T) ∈ remaining A := by
  have he := realigned_lifted D T (1 : Super T T)
  have ho : lifted D (1 : Super T T) = 1 := by
    rw [← one_kronecker_one, lifted_kron, one_kronecker_one, one_kronecker_one]
  rw [ho] at he
  rw [mem_remaining, ← he]
  exact A.mul_mem h.swap_mem h.exchange

theorem remaining_contract {X Y : Sq (T × T)} (hx : X ∈ remaining A) (hy : Y ∈ remaining A) :
    contract X Y ∈ remaining A := by
  have he := h.compose _ (mem_remaining.mp hx) _ (mem_remaining.mp hy)
  rw [contract_lifted] at he
  have hn : (Fintype.card D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply mem_remaining.mpr
  simpa only [inv_smul_smul₀ hn] using A.smul_mem he (Fintype.card D : ℂ)⁻¹

theorem remaining_trace {X : Sq (T × T)} (hx : X ∈ remaining A) :
    ∃ c : ℂ, traceLast X = c • (1 : Sq T) := by
  obtain ⟨Y, he⟩ := h.trace_first _ (mem_remaining.mp hx)
  rw [traceLast_lifted] at he
  obtain ⟨a⟩ := ‹Nonempty D›
  have hn : (Fintype.card D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨(Fintype.card D : ℂ)⁻¹ * Y a a, ?_⟩
  ext i j
  have hh := congrArg (fun M => M (a, i) (a, j)) he
  simp only [Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply, one_apply_eq,
    one_mul] at hh
  rw [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← hh, inv_mul_cancel_left₀ hn]

theorem closure : PairClosure (remaining A) where
  exchange := h.remaining_exchange
  compose := fun _ hx _ hy => h.remaining_contract hx hy
  trace_scalar := fun _ hx => h.remaining_trace hx

theorem spans [Nonempty T] {I : Type} [Fintype I] {F : I → Sq ((D × T) × (D × T))}
    (hs : Spans F A) :
    Spans (fun i => uncouple (traceFirstPair (F i))) h.closure.matrixSpace :=
  h.closure.spans (spans_remaining h.first hs)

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

theorem projections_of_two_levels
    (ht : Exposed k Γ r w (fun b => S.into b 1)) (hx : Exposed k Γ r (w ⊙ₕ w) S.partialSwap)
    (hf : Exposed k Γ a (w ⊙ₕ w) F) (hr : Copies k Γ r) (ha : Copies k Γ a) (hq : NoQ k Γ)
    (hs : ∀ b, Spans (fun i => S.pairSpace.pull b (F i)) (A b)) (hl : ∀ b, TwoLevels (A b))
    (hf' : ∀ b X, lifted (D b) X ∈ A b → lifted (D b) Xᴴ ∈ A b) :
    ∃ (Δ : Menu) (J : Type) (_ : Fintype J) (_ : DecidableEq J)
      (q : Bundle J) (P : ∀ b, J → Super (T b) (T b)),
      Extends k Γ Δ ∧ Copies k Δ q ∧
      SectorDisplay k Δ r q (ends w) S.secondCode P ∧ ∀ b, BlockLetters (P b) :=
  S.second_projections (S.display_matrix_space ht hx hf hr ha) ht hr ha hq
    (fun b => (hl b).spans (hs b)) (fun b => (hl b).closure.scalar_central
      (fun X h => mem_remaining.mpr (hf' b X (mem_remaining.mp h))))

end Corners
end
end Holant.Measurement
