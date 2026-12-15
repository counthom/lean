import Holant.MeasurementSpectator
import Holant.MeasurementFamilies

/-!
# Reordering the matrix-space projections jointly with the sectors

The hypotheses specify exposed gates only on the physical type. Arbitrary
first-factor multiplicities are carried through the matrix-space and
two-copy realizations. No coordinate map is itself used as a gate.
-/

namespace Holant.Measurement.Corners
open Matrix
open scoped Kronecker
noncomputable section

variable {W B I : Type} {D T : B → Type}
  [Fintype W] [∀ b, Fintype (D b)] [∀ b, DecidableEq (D b)]
  [∀ b, Fintype (T b)] [∀ b, DecidableEq (T b)]
  (S : Corners W (fun b => D b × T b))

def partialSwap (b : B) : Sq (W × W) :=
  S.pairSpace.into b (swapFirst (D b) (T b))

theorem partialSwap_trace (b : B) :
    (S.partialSwap b).trace = Fintype.card (D b × T b) * (Fintype.card (T b) : ℂ) := by
  rw [partialSwap, into_trace, swapFirst_trace]

theorem matchPair_eq (b : B) : S.matchPair b = S.pairSpace.into b 1 := by
  rw [matchPair, ← S.pair_kron, one_kronecker_one]

variable [∀ b, Nonempty (D b)]

def secondCode (b : B) : TraceEmbedding (T b × T b) (W × W) :=
  (S.matrixSpace.embedding b).after (TraceEmbedding.liftPair (D b))

def secondPair (b : B) : TraceEmbedding (T b × T b) (W × W) :=
  (S.pairSpace.embedding b).after (TraceEmbedding.liftPair (D b))

theorem secondCode_repr (b : B) (M : Sq (T b × T b)) :
    (S.secondCode b).repr M = S.matrixSpace.into b (lifted (D b) M) := by
  rw [← TraceEmbedding.liftPair_repr]
  rfl

theorem secondPair_repr (b : B) (M : Sq (T b × T b)) :
    (S.secondPair b).repr M = S.pairSpace.into b (lifted (D b) M) := by
  rw [← TraceEmbedding.liftPair_repr]
  rfl

theorem secondPair_kron (b : B) (X Y : Sq (T b)) :
    (S.secondPair b).repr (X ⊗ₖ Y) = S.into b (1 ⊗ₖ X) ⊗ₖ S.into b (1 ⊗ₖ Y) := by
  rw [secondPair_repr, lifted_kron, S.pair_kron]

theorem secondPair_match (b : B) (X : Sq (T b × T b)) :
    S.matchPair b * (S.secondPair b).repr X = (S.secondPair b).repr X := by
  rw [matchPair_eq, secondPair_repr, into_mul, Matrix.one_mul]

theorem secondPair_other {b c : B} (h : b ≠ c) (X : Sq (T c × T c)) :
    S.matchPair b * (S.secondPair c).repr X = 0 := by
  rw [matchPair_eq, secondPair_repr, into_other _ h]

theorem secondCode_realigned (b : B) (P : Super (T b) (T b)) :
    S.partialSwap b * realigned ((S.secondCode b).repr P) =
      (S.secondPair b).repr (realigned P) := by
  rw [partialSwap, secondCode_repr, S.realigned_into, into_mul,
    realigned_lifted, secondPair_repr]

theorem secondPair_bend (b : B) (P : Super (T b) (T b)) :
    bend ((S.secondPair b).repr (realigned P)) = (S.secondCode b).repr (shuffle P) := by
  rw [secondPair_repr, S.bend_into, bend_lifted, bend_realigned, secondCode_repr]

theorem secondPair_adjoint (b : B) {P : Super (T b) (T b)} (h : P.IsHermitian) :
    bend (reversePair ((S.secondPair b).repr (realigned P))) =
      (S.secondCode b).repr ((shuffle P)ᴴ) := by
  rw [secondPair_repr, S.reverse_into, S.bend_into, reverse_lifted, bend_lifted,
    bend_reverse_realigned h, secondCode_repr]

variable [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]
  {k : Subfield ℂ} {Γ : Menu} {a : Bundle I} {w : Bundle W} {r : Bundle B}
  {P : ∀ b, I → Super (T b) (T b)}

theorem display_pairs (h : SectorDisplay k Γ r a (ends w) S.secondCode P)
    (hx : Exposed k Γ r (w ⊙ₕ w) S.partialSwap)
    (hr : Copies k Γ r) (ha : Copies k Γ a) :
    SectorDisplay k Γ r a (w ⊙ₕ w) S.secondPair (fun b i => realigned (P b i)) := by
  have hh := (hx.lift_left ha).mul (Exposed.paired_order h) (hr.product ha)
  simp only [S.secondCode_realigned] at hh
  exact hh

omit [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I] in
theorem display_orders
    (h : SectorDisplay k Γ r a (w ⊙ₕ w) S.secondPair (fun b i => realigned (P b i)))
    (hp : ∀ b i, (P b i).IsHermitian) :
    SectorDisplay k Γ r a (ends w) S.secondCode (fun b i => shuffle (P b i)) ∧
    SectorDisplay k Γ r a (ends w) S.secondCode (fun b i => (shuffle (P b i))ᴴ) := by
  have hf := Exposed.bend h
  have hg := Exposed.bend (Exposed.reversePair h)
  simp only [S.secondPair_bend] at hf
  simp only [S.secondPair_adjoint _ (hp _ _)] at hg
  exact ⟨hf, hg⟩

variable [∀ b, Nonempty (T b)]

omit [Fintype I] [DecidableEq I] in
theorem second_dimension (ht : Exposed k Γ r w (fun b => S.into b 1))
    (hx : Exposed k Γ r (w ⊙ₕ w) S.partialSwap) (hr : Copies k Γ r) :
    ∃ Δ, Extends k Γ Δ ∧ Draw k Δ r (fun b => (Fintype.card (T b) : ℂ)) := by
  obtain ⟨Δ, t, h⟩ := hr.reweight ht.trace invMonoidWithZeroHom (fun _ hz => k.inv_mem hz)
  refine ⟨Δ, t, ?_⟩
  apply Draw.without_change ((hx.keep t).weight (hr.keep t) h).trace
  intro b
  change (((S.into b 1).trace)⁻¹ • S.partialSwap b).trace = _
  rw [trace_smul, smul_eq_mul, partialSwap_trace, into_trace, Matrix.trace_one,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

omit [∀ b, Nonempty (T b)] in
theorem scale_pairs
    (h : SectorDisplay k Γ r a (w ⊙ₕ w) S.secondPair (fun b i => realigned (P b i)))
    (hd : Draw k Γ r (fun b => (Fintype.card (T b) : ℂ)))
    (hr : Copies k Γ r) (ha : Copies k Γ a) :
    SectorDisplay k Γ r a (w ⊙ₕ w) S.secondPair
      (fun b i => (Fintype.card (T b) : ℂ) • realigned (P b i)) := by
  have hf := Exposed.weight h (hr.product ha) (Draw.pair hd (ha.ones true))
  simp only [SectorDisplay, map_smul]
  simp only [mul_one] at hf
  exact hf

end
end Holant.Measurement.Corners
