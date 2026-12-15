import Holant.MeasurementTwist

/-!
# From exposed one-copy and two-copy data to the basis lemmas

The trace projection and exchange are obtained from the one-copy span.
All coordinates, including the second-factor change of frame, are used
only in proofs of identities of the resulting physical gates.
-/

namespace Holant.MatrixSystem
open Matrix Classical Measurement
noncomputable section

variable {W I J : Type} [Fintype W] [DecidableEq W] {S : Subalgebra ℂ (Sq W)}
  (d : MatrixSystem S)

local instance : ∀ x, Nonempty (d.parts.W x) := d.parts.neW

def sharp (X : S) : Sq W := d.into (fun b => (d.alg X b)ᴴ)

theorem sharp_mem (X : S) : d.sharp X ∈ S := (d.alg.symm _).property

theorem sharp_apply (X : S) (b : d.X) :
    d.alg ⟨d.sharp X, d.sharp_mem X⟩ b = (d.alg X b)ᴴ := by
  change d.alg (d.alg.symm (fun b => (d.alg X b)ᴴ)) b = _
  rw [d.alg.apply_symm_apply]

/-- After choosing the first algebra coordinates, the hypothesis at
level two is stated in any suitable multiplicity-space frame. -/
def CompatibleLevels (Z : I → Sq (W × W)) : Prop :=
  ∃ (U : ∀ b, RayMatrix (d.parts.W b))
    (A : ∀ b, Subalgebra ℂ (Sq ((d.D b × d.parts.W b) × (d.D b × d.parts.W b)))),
    (∀ b, Spans (fun i => (d.sectorFrames.reframe U).pairSpace.pull b (Z i)) (A b)) ∧
    (∀ b, TwoLevels (A b)) ∧ ∀ b X, lifted (d.D b) X ∈ A b → lifted (d.D b) Xᴴ ∈ A b

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {k : Subfield ℂ} [IsAlgClosed k] [ConjField k] {Γ : Menu}
  {w : Bundle W} {a : Bundle I} {c : Bundle J}
  {F : J → Sq W} {Z : I → Sq (W × W)}

omit [Fintype I] [DecidableEq I] in
theorem label_input (h : Exposed k Γ c w F) (hc : Copies k Γ c)
    (hq : NoQ k Γ) (hs : Spans F S) :
    ∃ (Δ : Menu) (r : Bundle d.X), Extends k Γ Δ ∧ Copies k Δ r ∧
      Exposed k Δ r w d.central ∧ Exposed k Δ r (w ⊙ₕ w) d.sectorFrames.partialSwap := by
  obtain ⟨_, P, hp, he⟩ := h.trace_projection hc.over hc.alphabet hq hs
    (h.separates hc hs d.trace_faithful)
  obtain ⟨m⟩ := d.split hc.over hp he
  let : Nonempty d.X := m.ne
  have hr : Copies k m.prior (label d.X m.n) := Copies.atom m.labels
  have ht : Exposed k m.prior (label d.X m.n) w d.central := m.labels.controlDraw true
  exact ⟨m.prior, _, m.extension, hr, ht, d.expose_swaps ht hr m.swap⟩

theorem factors (h : Exposed k Γ c w F) (hc : Copies k Γ c) (hs : Spans F S)
    (hn : Exposed k Γ c w (fun j => d.sharp ⟨F j, hs.mem j⟩))
    (hz : Exposed k Γ a (w ⊙ₕ w) Z) (ha : Copies k Γ a) (hl : d.CompatibleLevels Z)
    (hq : NoQ k Γ) : ∃ Δ, Extends k Γ Δ ∧ HasFactors k Δ w := by
  obtain ⟨Λ, r, u, hr, ht, hx⟩ := d.label_input h hc hq hs
  obtain ⟨U, A, hv, he, hf'⟩ := hl
  let L := d.sectorFrames.reframe U
  have hg : Exposed k Λ r w (fun b => L.into b 1) := by
    simp only [L, Corners.reframe_one, d.sector_identity]
    exact ht
  have hb : Exposed k Λ r (w ⊙ₕ w) L.partialSwap := by
    rw [show L.partialSwap = d.sectorFrames.partialSwap from funext (d.sectorFrames.reframe_swap U)]
    exact hx
  have hf : ∑ b, L.into b 1 = 1 := by
    simp only [L, Corners.reframe_one, d.sector_identity, d.total]
  have hm := d.sectorFrames.display_first_reframe U
    (d.display_letters ht (h.keep u) hs.mem)
  have hn' := d.sectorFrames.display_first_reframe U
    (d.display_letters ht (hn.keep u) (fun j => d.sharp_mem ⟨F j, hs.mem j⟩))
  have ho : SectorDisplay k Λ r c w L.first (fun b j => (d.letters hs.mem b j)ᴴ) := by
    have hh : d.letters (fun j => d.sharp_mem ⟨F j, hs.mem j⟩) =
        (fun b j => (d.letters hs.mem b j)ᴴ) := by
      funext b j
      exact d.sharp_apply _ _
    rw [hh] at hn'
    exact hn'
  let : Nonempty W := w.nonempty
  let : Nonempty d.X := d.nonempty
  obtain ⟨Δ, K, f, s, q, P, t, hcop, hp, hbl⟩ := L.projections_of_two_levels
    hg hb (hz.keep u) hr (ha.keep u) (hq.later u.reach) hv he hf'
  exact ⟨Δ, u.trans t, d.X, inferInstance, inferInstance, inferInstance,
    d.D, d.parts.W, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    d.parts.neW, L, J, K, inferInstance, inferInstance, f, s, r, c, q, d.letters hs.mem,
    P, hr.keep t, hc.keep (u.trans t), hcop, hg.keep t, hf, hb.keep t, hm.keep t,
    ho.keep t, d.letters_span hs, hp, hbl⟩

end
end Holant.MatrixSystem
