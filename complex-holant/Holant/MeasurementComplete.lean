import Holant.MeasurementLevelPair
import Holant.MeasurementRegularExpose

/-!
# Uniformly oriented measurement on a finite list of physical types

The input consists of the exposed spans in degrees one and two, with the
matched contraction laws and nondegenerate traces. The proof constructs a
positive adjoint for the first algebra and uses only trace duality for the
second algebra. The internal frames, projective groups and code are all
derived from the input. No hypotheses about higher levels are used.
-/

namespace Holant
open Matrix Classical Measurement
noncomputable section

variable {W I J : Type} [Fintype W] [DecidableEq W]
  {S : Subalgebra ℂ (Sq W)} {H : Submodule ℂ (Sq (W × W))}
  {k : Subfield ℂ} {Γ Δ : Menu} {w : Bundle W}

namespace MatrixSystem
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [IsAlgClosed k] [ConjField k]
  (d : MatrixSystem S) {a : Bundle I} {c : Bundle J} {F : J → Sq W} {Z : I → Sq (W × W)}

local instance : ∀ x, Nonempty (d.parts.W x) := d.parts.neW

theorem paired_of_levels (h : Exposed k Γ c w F) (hc : Copies k Γ c) (hs : Spans F S)
    (hn : Exposed k Γ c w (fun j => d.sharp ⟨F j, hs.mem j⟩))
    (hz : Exposed k Γ a (w ⊙ₕ w) Z) (ha : Copies k Γ a)
    (hv : Submodule.span ℂ (Set.range Z) = H) (hl : LevelPair S H)
    (hq : NoQ k Γ) : ∃ Δ, Extends k Γ Δ ∧ HasPaired k Δ w := by
  obtain ⟨Λ, r, u, hr, ht, hx⟩ := d.label_input h hc hq hs
  have hg : Exposed k Λ r w (fun b => d.sectorFrames.into b 1) := by
    simp only [d.sector_identity]
    exact ht
  have hf : ∑ b, d.sectorFrames.into b 1 = 1 := by
    simp only [d.sector_identity, d.total]
  have hm := d.display_letters ht (h.keep u) hs.mem
  have ho : SectorDisplay k Λ r c w d.sectorFrames.first
      (fun b j => (d.letters hs.mem b j)ᴴ) := by
    have hh : d.letters (fun j => d.sharp_mem ⟨F j, hs.mem j⟩) =
        (fun b j => (d.letters hs.mem b j)ᴴ) := by
      funext b j
      exact d.sharp_apply _ _
    rw [← hh]
    exact d.display_letters ht (hn.keep u) _
  let : Nonempty W := w.nonempty
  let : Nonempty d.X := d.nonempty
  obtain ⟨Ξ, G, g, f, Q, L, l, m, q, Y, t, _, hcop, hy, hp⟩ :=
    d.sectorFrames.bilinear_two_levels hg hx (hz.keep u) hr (ha.keep u) (hq.later u.reach)
      (d.pair_spans hl hv) (d.pair_laws hl) (d.pair_faithful hl)
  obtain ⟨Δ, e, hb⟩ := d.sectorFrames.both_factors (hm.keep t) (ho.keep t) (hg.keep t)
    (hr.keep t) (hc.keep (u.trans t)) (hq.later (u.trans t).reach)
    (fun _ hz => ConjField.closed hz) (d.letters_span hs) Q hy hcop hp hf
  exact ⟨Δ, (u.trans t).trans e, hb⟩

end MatrixSystem

namespace Measurement

/-- Two physical spanning families. The second space need only be
supported on matched sectors. -/
def ExposedPair (k : Subfield ℂ) (Γ : Menu) (w : Bundle W) : Prop :=
  ∃ (J I : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Fintype I) (_ : DecidableEq I)
    (c : Bundle J) (a : Bundle I) (S : Subalgebra ℂ (Sq W))
    (F : J → Sq W) (Z : I → Sq (W × W)),
    Copies k Γ c ∧ Exposed k Γ c w F ∧ Spans F S ∧ TraceFaithful S ∧
    Copies k Γ a ∧ Exposed k Γ a (w ⊙ₕ w) Z ∧ LevelPair S (Submodule.span ℂ (Set.range Z))

theorem ExposedPair.keep (h : ExposedPair k Γ w) (t : Extends k Γ Δ) : ExposedPair k Δ w := by
  obtain ⟨J, I, f, u, g, v, c, a, S, F, Z, hc, he, hs, ht, ha, hz, hl⟩ := h
  exact ⟨J, I, f, u, g, v, c, a, S, F, Z, hc.keep t, he.keep t, hs, ht,
    ha.keep t, hz.keep t, hl⟩

variable [IsAlgClosed k] [ConjField k]

theorem ExposedPair.paired (h : ExposedPair k Γ w) (hq : NoQ k Γ) :
    ∃ Δ, Extends k Γ Δ ∧ HasPaired k Δ w := by
  obtain ⟨J, I, f, u, g, v, c, a, S, F, Z, hc, he, hs, ht, ha, hz, hl⟩ := h
  obtain ⟨d, Λ, t, hn⟩ := he.positive_adjoint hc hq hs ht
  obtain ⟨Δ, t', hb⟩ := d.paired_of_levels (he.keep t) (hc.keep t) hs hn (hz.keep t)
    (ha.keep t) rfl hl (hq.later t.reach)
  exact ⟨Δ, t.trans t', hb⟩

/-- All types on the fixed finite list use the same positive number
of copies. Each type has its own exposed refinement and measurements. -/
theorem measure_exposed_pairs {T : Type} [Fintype T] {W : T → Type}
    [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] {w : ∀ i, Bundle (W i)}
    (h : ∀ i, ExposedPair k Γ (w i)) (hg : Γ.over k) (hq : NoQ k Γ) :
    ∃ (N : ℕ) (_ : Nonempty (Index (2 * N)))
      (v : Index (2 * N) → Index (2 * N) ⊕ Index (2 * N) → ℤ) (Δ : Menu),
      0 < N ∧ Fintype.card (Index (2 * N) ⊕ Index (2 * N)) = 16 * N ∧
      IntegerRows (2 * N) v ∧ Extends k Γ Δ ∧ ∀ i, Measured k Δ (w i) v := by
  obtain ⟨Λ, t, hp⟩ := finite_extensions hg (fun i Θ => HasPaired k Θ (w i))
    (fun _ _ _ a b => a.keep b)
    (fun i _ s => ((h i).keep s).paired (hq.later s.reach))
  obtain ⟨N, f, v, Δ, hn, hm, hv, u, hh⟩ :=
    measure_paired_list hp t.over (hq.later t.reach) (fun _ hz => ConjField.closed hz)
  exact ⟨N, f, v, Δ, hn, hm, hv, t.trans u, hh⟩

end Measurement
end
end Holant
