import Holant.MeasurementImage
import Holant.MeasurementLabels

/-!
# Naming an alphabet on the image of its support

The support is the normalized sum over every physical label. After naming
the image, the ordinary resolution rule applies there. Both conversion
maps remain available. Thus the exact labels also control the original
partially supported gates, and can transfer other gates carried by the
original indexed presentation.
-/

namespace Holant.Measurement
open Matrix
noncomputable section

variable {I B D G : Type} [Fintype D] [Fintype G] [Nonempty G]
  {k : Subfield ℂ} {Γ Δ : Menu} {b : Bundle D} {a : Bundle I} {c : Bundle B}
  {F : I → Sq D} {P : G → Sq D}

/-- The exact labels live on the image of the sum of the lines. -/
def NamedLines (k : Subfield ℂ) (Γ : Menu) (b : Bundle D) (P : G → Sq D) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Nonempty A)
    (u : Bundle A) (E : Matrix D A ℂ) (R : Matrix A D ℂ) (n : ℕ),
    E * R = ∑ g, P g ∧ R * E = 1 ∧ HasMap k Γ b u E ∧ HasMap k Γ u b R ∧
    Labels k Γ n u (fun g => R * P g * E) ∧ Resolution (fun g => R * P g * E)

theorem NamedLines.keep (h : NamedLines k Γ b P) (f : Extends k Γ Δ) : NamedLines k Δ b P := by
  obtain ⟨A, d, r, w, u, E, R, n, h₁, h₂, he, hr, hl, hs⟩ := h
  exact ⟨A, d, r, w, u, E, R, n, h₁, h₂, Draw.mono f.keep he, Draw.mono f.keep hr,
    ⟨f.over, fun s => f.keep (hl.read s), fun s i => f.keep (hl.fix s i),
      fun s => f.keep (hl.triple s)⟩, hs⟩

namespace PartialResolution
variable (h : PartialResolution P)
include h

theorem expose [DecidableEq G] (hn : NamedLines k Γ b P) :
    ∃ (n : ℕ), Copies k Γ (label G n) ∧ Exposed k Γ (label G n) b P := by
  obtain ⟨A, d, r, w, u, E, R, n, h₁, h₂, he, hr, hl, hs⟩ := hn
  have hh : Exposed k Γ (label G n) u (fun g => R * P g * E) := hl.controlDraw true
  refine ⟨n, Copies.atom hl, ?_⟩
  apply Draw.without_change (hh.coordinates he hr)
  rintro ⟨g, x, y⟩
  change (E * (R * P g * E) * R) x y = _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h₁, h.left, Matrix.mul_assoc, h₁, h.right]

variable [Fintype I] [DecidableEq I]

omit [Nonempty G] in
theorem support_exposed (hf : Exposed k Γ a b F) (hc : Copies k Γ a)
    (ha : Presents F P) :
    ∃ Λ, Extends k Γ Λ ∧ Has k Λ b (∑ g, P g) := by
  have hs : Draw k Γ a (fun i => ∑ j, (F i * F j).trace) := by
    apply Draw.without_change ((hf.product hf).sum_labels hc).trace
    intro i
    rw [trace_sum]
  obtain ⟨Λ, e, ht⟩ := hc.reweight hs invMonoidWithZeroHom (fun _ hz => k.inv_mem hz)
  refine ⟨Λ, e, ?_⟩
  rw [← h.average ha F P (fun _ _ h => h)]
  exact ((hf.keep e).weight (hc.keep e) ht).sum (hc.keep e)

theorem name [DecidableEq D] (hf : Exposed k Γ a b F) (hc : Copies k Γ a)
    (ha : Presents F P) : ∃ Δ, Extends k Γ Δ ∧ NamedLines k Δ b P := by
  obtain ⟨Λ, e, hs⟩ := h.support_exposed hf hc ha
  obtain ⟨A, d, r, w, E, R, Θ, u, h₁, h₂, f, he, hr⟩ :=
    supported_image e.over hs h.supported h.support_ne_zero
  have hu := h.restrict h₁ h₂
  have hv := ((hf.keep (e.trans f)).coordinates hr he)
  have hc' := hc.keep (e.trans f)
  have hm (i : I) : R * F i * E = 0 ∨ ∃ g, R * F i * E = R * P g * E := by
    rcases ha.valid i with hz|⟨g, hg⟩
    · exact Or.inl (by rw [hz, Matrix.mul_zero, Matrix.zero_mul])
    · exact Or.inr ⟨g, by rw [hg]⟩
  have hn (g : G) : ∃ i, R * F i * E = R * P g * E := by
    obtain ⟨i, hi⟩ := ha.full g
    exact ⟨i, by rw [hi]⟩
  obtain ⟨Δ, n, p, hl⟩ := hu.labels hv hc' hm hn
  exact ⟨Δ, (e.trans f).trans p, A, d, r, w, u, E, R, n, h₁, h₂,
    Draw.mono p.keep he, Draw.mono p.keep hr, hl, hu⟩

omit [Nonempty G] in
theorem transfer [DecidableEq G] {t : Bundle G} {V : I → Sq B} {Q : G → Sq B}
    (hf : Exposed k Γ a b F) (hc : Copies k Γ a) (ha : Presents F P)
    (hp : Exposed k Γ t b P) (ht : Copies k Γ t) (hv : Exposed k Γ a c V)
    (he : ∀ i g, F i = P g → V i = Q g) :
    ∃ Δ, Extends k Γ Δ ∧ Exposed k Δ t c Q := by
  have hs : Draw k Γ t (fun g => ∑ j, (P g * F j).trace) := by
    apply Draw.without_change ((hp.product hf).sum_labels hc).trace
    intro i
    rw [trace_sum]
  obtain ⟨Λ, e, hw⟩ := ht.reweight hs invMonoidWithZeroHom (fun _ hz => k.inv_mem hz)
  have hu := ((hv.lift_right ht).weight (ht.product hc) (hp.product hf).trace).sum_labels hc
  refine ⟨Λ, e, ?_⟩
  apply Draw.without_change ((hu.keep e).weight (ht.keep e) hw)
  rintro ⟨g, x, y⟩
  have hi (i : I) : (P g * F i).trace • V i = (P g * F i).trace • Q g := by
    rcases ha.valid i with hz|⟨t, h₁⟩
    · simp [hz]
    by_cases h₂ : g = t
    · subst t
      rw [he i g h₁]
    · rw [h₁, h.disjoint _ _ h₂, trace_zero, zero_smul, zero_smul]
  change ((∑ j, (P g * F j).trace)⁻¹ • (∑ j, (P g * F j).trace • V j)) x y = _
  simp_rw [hi]
  rw [← Finset.sum_smul, inv_smul_smul₀ (h.multiplicity_ne_zero ha g)]

end PartialResolution
end
end Holant.Measurement
