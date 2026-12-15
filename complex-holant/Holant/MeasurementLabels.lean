import Holant.MeasurementPartial

/-!
# Removing repetitions and unused labels from a resolution

For a presented list of rank-one idempotents the trace of the product
counts equality of nonzero labels. Summing one copy of this table counts
multiplicities. A single reciprocal power followed by the agreement rule
exposes the exact new alphabet.
-/

namespace Holant.Measurement.Resolution
open Matrix
open scoped Kronecker
noncomputable section

variable {G D I : Type} [Fintype G] [Fintype D] [DecidableEq D]
  {P : G → Sq D} (h : Resolution P)

def sectors : Sectors D G where
  proj := P
  nonzero g := by
    intro he
    have hr := h.rank g
    rw [he, rank_zero] at hr
    exact Nat.zero_ne_one hr
  disjoint x y := by
    split
    · subst y
      exact h.idempotent x
    · exact h.disjoint x y ‹x ≠ y›
  total := by
    rw [h.complete]
    ext i j
    simp [Matrix.one_apply]

include h in
theorem trace_one (g : G) : (P g).trace = 1 := by
  have hp : IsIdempotentElem (Matrix.toLin' (P g)) := (h.idempotent g).map Matrix.toLinAlgEquiv'
  have he := (LinearMap.IsIdempotentElem.isProj_range _ hp).trace
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ D)] at he
  change (LinearMap.toMatrix' (Matrix.toLin' (P g))).trace = ((P g).rank : ℂ) at he
  rw [LinearMap.toMatrix'_toLin', h.rank, Nat.cast_one] at he
  exact he

include h in
theorem partial_resolution : PartialResolution P :=
  ⟨h.idempotent, h.disjoint, h.trace_one⟩

variable [Fintype I] {F : I → Sq D}

include h in
theorem average_agreement (ha : ∀ i, F i = 0 ∨ ∃ g, F i = P g)
    (hr : ∀ g, ∃ i, F i = P g) :
    (∑ i, (∑ j, (F i * F j).trace)⁻¹ • (F i ⊗ₖ F i)) = agreement P :=
  h.partial_resolution.average ⟨ha, hr⟩ (fun i => F i ⊗ₖ F i) (fun g => P g ⊗ₖ P g)
    (fun _ _ he => by rw [he])

variable [DecidableEq I] [Nonempty G] {k : Subfield ℂ} {Γ : Menu}
  {a : Bundle I} {b : Bundle D}

include h in
theorem labels (hf : Exposed k Γ a b F) (hc : Copies k Γ a)
    (ha : ∀ i, F i = 0 ∨ ∃ g, F i = P g) (hr : ∀ g, ∃ i, F i = P g) :
    ∃ (Δ : Menu) (n : ℕ), Extends k Γ Δ ∧ Labels k Δ n b P := by
  have hs : Draw k Γ a (fun i => ∑ j, (F i * F j).trace) := by
    apply Draw.without_change ((hf.product hf).sum_labels hc).trace
    intro i
    rw [trace_sum]
  obtain ⟨Λ, e, ht⟩ := hc.reweight hs invMonoidWithZeroHom (fun _ hz => k.inv_mem hz)
  have hg : Has k Λ (b ⊙ₕ b) (agreement P) := by
    rw [← h.average_agreement ha hr]
    exact (((hf.tensor hf hc).keep e).weight (hc.keep e) ht).sum (hc.keep e)
  have ho (g : G) : Over k (P g) := by
    obtain ⟨i, hi⟩ := hr g
    rw [← hi]
    exact (hf.pin hc i).over hc.over
  obtain ⟨Δ, n, f, hl⟩ := Extends.labels h.sectors e.over ho hg
  exact ⟨Δ, n, e.trans f, hl⟩

end
end Holant.Measurement.Resolution
