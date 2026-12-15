import Holant.MeasurementTraceSpan

/-!
# Naming all the matrix-space central projections on their support

Use the image rule once for the sum of the sector identities. The product
algebra is unital on that image. Its joint central labels can be brought
back through the two image maps and matched to the old sector label.
-/

namespace Holant.Measurement.TraceFamily
open Matrix Classical
noncomputable section

variable {W B I : Type} {D : B → Type}
  [Fintype W] [DecidableEq W] [Fintype B] [DecidableEq B]
  [∀ b, Fintype (D b)] [∀ b, DecidableEq (D b)]
  (F : TraceFamily W D) {C : ∀ b, Subalgebra ℂ (Sq (D b))} (d : ∀ b, MatrixSystem (C b))

def padded (b : B) (p : Pieces d) : Sq (D b) :=
  Pi.single (M := fun b => Sq (D b)) p.1 ((d p.1).central p.2) b

omit [Fintype B] in
theorem padded_presents (b : B) : Presents (padded d b) (d b).central := by
  constructor
  · rintro ⟨c, j⟩
    by_cases h : b = c
    · subst c
      exact Or.inr ⟨j, Pi.single_eq_same _ _⟩
    · exact Or.inl (Pi.single_eq_of_ne h _)
  · intro j
    exact ⟨⟨b, j⟩, Pi.single_eq_same _ _⟩

omit [DecidableEq W] [Fintype B] in
theorem padded_repr (b c : B) (j : (d c).X) :
    (F.E b).repr 1 * (F.E c).repr ((d c).central j) = (F.E b).repr (padded d b ⟨c, j⟩) := by
  by_cases h : b = c
  · subst c
    rw [← (F.E b).mul, Matrix.one_mul, padded, Pi.single_eq_same]
  · rw [F.off h, padded, Pi.single_eq_of_ne h, map_zero]

variable [Fintype I] [DecidableEq I] {M : ∀ b, I → Sq (D b)}
  {k : Subfield ℂ} [IsAlgClosed k] [ConjField k] {Γ : Menu}
  {a : Bundle I} {w : Bundle W} {r : Bundle B}

theorem display_central_full (h : F.support = 1) (hm : SectorDisplay k Γ r a w F.E M)
    (ht : Exposed k Γ r w (fun b => (F.E b).repr 1)) (hr : Copies k Γ r)
    (ha : Copies k Γ a) (hq : NoQ k Γ) (hs : ∀ b, Spans (M b) (C b)) :
    ∃ (Δ : Menu) (q : Bundle (Pieces d)), Extends k Γ Δ ∧ Copies k Δ q ∧
      SectorDisplay k Δ r q w F.E (padded d) := by
  obtain ⟨Δ, n, f, t, hl⟩ := Exposed.system_labels hm (hr.product ha) hq
    (F.spans_whole h d hs) (F.system h d)
  have he : Exposed k Δ (label (Pieces d) n) w (F.system h d).central := hl.controlDraw true
  refine ⟨Δ, label (Pieces d) n, t, Copies.atom hl, ?_⟩
  apply Draw.without_change ((ht.keep t).product he)
  rintro ⟨⟨b, c, j⟩, x, y⟩
  change ((F.E b).repr 1 * (F.system h d).central ⟨c, j⟩) x y = _
  rw [F.system_central, F.padded_repr]

variable [Nonempty B] [∀ b, Nonempty (D b)]

theorem display_central (hm : SectorDisplay k Γ r a w F.E M)
    (ht : Exposed k Γ r w (fun b => (F.E b).repr 1)) (hr : Copies k Γ r)
    (ha : Copies k Γ a) (hq : NoQ k Γ) (hs : ∀ b, Spans (M b) (C b)) :
    ∃ (Δ : Menu) (q : Bundle (Pieces d)), Extends k Γ Δ ∧ Copies k Δ q ∧
      SectorDisplay k Δ r q w F.E (padded d) := by
  obtain ⟨A, f, u, n, V, R, Λ, v, h, g, t, hv, hl⟩ :=
    supported_image hr.over (ht.sum hr) F.idempotent F.nonzero
  have he : Exposed k Λ r v (fun b => ((F.restrict h).E b).repr 1) :=
    (ht.keep t).coordinates hl hv
  obtain ⟨Δ, q, e, hc, hp⟩ := (F.restrict h).display_central_full d (F.restrict_support h g)
    (F.display_restrict h (hm.keep t) hv hl) he (hr.keep t) (ha.keep t) (hq.later t.reach) hs
  exact ⟨Δ, q, t.trans e, hc, F.display_recover h hp (Draw.mono e.keep hv) (Draw.mono e.keep hl)⟩

end
end Holant.Measurement.TraceFamily
