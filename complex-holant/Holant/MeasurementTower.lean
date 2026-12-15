import Holant.MeasurementRegularExpose

/-!
# Uniformly oriented measurements from two exposed levels

The one-copy algebra is specified by its spanning family and separating
testers. Its positive adjoint, matrix units and exchanges are derived.
At the second level the hypotheses are the spanning and contraction laws,
full exchange in the span, and existence of a suitable Hilbert frame on
each remaining multiplicity space.
-/

namespace Holant.Measurement
open Matrix
noncomputable section

variable {W : Type} [Fintype W] [DecidableEq W] {k : Subfield ℂ} {Γ Δ : Menu} {w : Bundle W}

/-- The two levels needed for a physical type. The second family is
fixed before choosing the matrix units. Its restriction is described
in the chosen matrix units, with the second-factor frame free. -/
def HasLevels (k : Subfield ℂ) (Γ : Menu) (w : Bundle W) : Prop :=
  ∃ (J I : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Fintype I) (_ : DecidableEq I)
    (c : Bundle J) (a : Bundle I) (S : Subalgebra ℂ (Sq W))
    (F : J → Sq W) (Z : I → Sq (W × W)),
    Copies k Γ c ∧ Exposed k Γ c w F ∧ Spans F S ∧ Separates S {T | Has k Γ w T} ∧
    Copies k Γ a ∧ Exposed k Γ a (w ⊙ₕ w) Z ∧ ∀ d : MatrixSystem S, d.CompatibleLevels Z

theorem HasLevels.keep (h : HasLevels k Γ w) (t : Extends k Γ Δ) : HasLevels k Δ w := by
  obtain ⟨J, I, f, u, g, v, c, a, S, F, Z, hc, he, hs, ht, ha, hz, hl⟩ := h
  refine ⟨J, I, f, u, g, v, c, a, S, F, Z, hc.keep t, he.keep t, hs, ?_,
    ha.keep t, hz.keep t, hl⟩
  exact fun X hx hX => ht X hx (fun T hT => hX T (HasMap.keep hT t))

variable [IsAlgClosed k] [ConjField k]

theorem HasLevels.factors (h : HasLevels k Γ w) (hq : NoQ k Γ) :
    ∃ Δ, Extends k Γ Δ ∧ HasFactors k Δ w := by
  obtain ⟨J, I, f, u, g, v, c, a, S, F, Z, hc, he, hs, ht, ha, hz, hl⟩ := h
  have hf := he.faithful hc.over hc.alphabet hq hs ht
  obtain ⟨d, Λ, t, hn⟩ := he.positive_adjoint hc hq hs hf
  obtain ⟨Δ, t', hb⟩ := d.factors (he.keep t) (hc.keep t) hs hn (hz.keep t) (ha.keep t)
    (hl d) (hq.later t.reach)
  exact ⟨Δ, t.trans t', hb⟩

theorem measure_two_levels {T : Type} [Fintype T] {W : T → Type}
    [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] {w : ∀ i, Bundle (W i)}
    (h : ∀ i, HasLevels k Γ (w i)) (hg : Γ.over k) (hq : NoQ k Γ) :
    ∃ (N : ℕ) (_ : Nonempty (Index (2 * N)))
      (v : Index (2 * N) → Index (2 * N) ⊕ Index (2 * N) → ℤ) (Δ : Menu),
      0 < N ∧ Fintype.card (Index (2 * N) ⊕ Index (2 * N)) = 16 * N ∧
      IntegerRows (2 * N) v ∧ Extends k Γ Δ ∧ ∀ i, Measured k Δ (w i) v := by
  obtain ⟨Λ, t, hp⟩ := finite_extensions hg (fun i Θ => HasFactors k Θ (w i))
    (fun _ _ _ a b => a.keep b)
    (fun i _ s => ((h i).keep s).factors (hq.later s.reach))
  obtain ⟨N, f, v, Δ, hn, hm, hv, u, hh⟩ :=
    measure_factor_list hp t.over (hq.later t.reach) (fun _ hz => ConjField.closed hz)
  exact ⟨N, f, v, Δ, hn, hm, hv, t.trans u, hh⟩

end
end Holant.Measurement
