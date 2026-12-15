import Holant.MeasurementFamilies
import Holant.MeasurementOneAssembly

/-!
# Refinement of all first factors at once

The physical inverse is taken once on a map controlled by the whole
tuple of current labels. The Gram arguments take place separately in
the proof coordinates of each sector. The final depth is bounded by the
sum of the first-factor dimensions.
-/

namespace Holant.Measurement.SectorDisplay
open Matrix
noncomputable section

variable {W B I J : Type} {D : B → Type} [Fintype W] [∀ b, Fintype (D b)]
  [∀ b, DecidableEq (D b)] [Fintype B] [DecidableEq B]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {k : Subfield ℂ} {Γ : Menu} {a : Bundle I} {c : Bundle J} {w : Bundle W} {r : Bundle B}
  {E : ∀ b, TraceEmbedding (D b) W} {P : ∀ b, I → Sq (D b)}
  {M : ∀ b, J → Sq (D b)}

theorem terminal (h : SectorDisplay k Γ r c w E M)
    (hn : SectorDisplay k Γ r c w E (fun b j => (M b j)ᴴ))
    (hp : SectorDisplay k Γ r a w E P) (hr : Copies k Γ r)
    (ha : Copies k Γ a) (hc : Copies k Γ c) (ho : ∀ b i, Projection (P b i))
    (hq : NoQ k Γ) (hs : ∀ b, Submodule.span ℂ (Set.range (M b)) = ⊤)
    (hu : ∀ b i, Remaining (M b) (P b i) 0) (b : B) (i : I) :
    ScaledFrame (P b i) (restrictTo (P b i) (M b)) := by
  obtain ⟨hf, hg⟩ := h.pin_both hn hp hr ha hc ho b i
  have ht := hf.gram_test hg hc hq
  have ht' := hg.gram_test (by simpa only [conjTranspose_conjTranspose] using hf) hc hq
  have he : Corner.Unchanged (P b i) (restrictTo (P b i) (M b)) := by
    rcases hu b i with hz | he
    · have h₀ := (ho b i).zero_of_rank_zero (Nat.eq_zero_of_le_zero hz)
      intro j
      left
      have hh := (next_blocks (ho b i) (hs b) ht).supported j
      exact hh.symm.trans (by rw [h₀, Matrix.mul_zero])
    · exact he
  have hh := (ho b i).corner (hs b)
  exact ⟨hh, hh.unchanged_scalar ht ht' he⟩

variable [DecidableEq W]

theorem next (h : SectorDisplay k Γ r c w E M)
    (hn : SectorDisplay k Γ r c w E (fun b j => (M b j)ᴴ))
    (hp : SectorDisplay k Γ r a w E P) (hr : Copies k Γ r)
    (ha : Copies k Γ a) (hc : Copies k Γ c) (ho : ∀ b i, Projection (P b i))
    (hs : ∀ b, Submodule.span ℂ (Set.range (M b)) = ⊤) :
    ∃ Δ, Extends k Γ Δ ∧ SectorDisplay k Δ r (a ⊙ₕ c) w E
      (fun b x => nextBlock (M b) (P b x.1) x.2) := by
  let L (b : B) (i : I) := restrictTo (P b i) (M b)
  let Q (z : B × I) (j : J) := (E z.1).repr ((L z.1 z.2 j)ᴴ * L z.1 z.2 j)
  let R (z : B × I) := (E z.1).repr (P z.1 z.2)
  let H (z : B × I) := ∑ j, Q z j
  have hd (b : B) (i : I) : Corner (P b i) (L b i) := (ho b i).corner (hs b)
  obtain ⟨hf, hg⟩ := h.restrict_both hn hp hr ha hc ho
  have hq : Exposed k Γ ((r ⊙ₕ a) ⊙ₕ c) w (fun z => Q z.1 z.2) :=
    Exposed.on_labels (hg.mul hf hr (ha.product hc)) (.assoc _ _ _)
  have hh : Exposed k Γ (r ⊙ₕ a) w H := hq.sum_labels hc
  have hi (z : B × I) : IsIdempotentElem (R z) :=
    (E z.1).map_idempotent (ho z.1 z.2).idem
  have hl (z : B × I) : R z * H z = H z := by
    simp only [H, R, Q, Matrix.mul_sum, ← TraceEmbedding.mul, (hd z.1 z.2).product_left]
  have hrt (z : B × I) : H z * R z = H z := by
    simp only [H, R, Q, Matrix.sum_mul, ← TraceEmbedding.mul, (hd z.1 z.2).product_right]
  have hu (z : B × I) : IsUnit (1 - R z + H z) := (E z.1).gram_unit (hd z.1 z.2)
  obtain ⟨Δ, t, ht⟩ := hh.support_inverse hp (hr.product ha) hi hl hrt hu
  have hx := (ht.lift_left (hc.keep t)).mul (hq.keep t) (((hr.product ha).product hc).keep t)
  have he (z : (B × I) × J) :
      (1 - R z.1 + H z.1)⁻¹ * R z.1 * Q z.1 z.2 =
        (E z.1.1).repr (normalizedProducts (P z.1.1 z.1.2) (L z.1.1 z.1.2) z.2) :=
    (E z.1.1).gram_normalized (hd z.1.1 z.1.2) z.2
  rw [funext he] at hx
  have hy : SectorDisplay k Δ r (a ⊙ₕ c) w E
      (fun b x => normalizedProducts (P b x.1) (L b x.1) x.2) :=
    hx.on_labels (.symm (.assoc _ _ _))
  obtain ⟨Λ, f, hz⟩ := hy.normalize_trace (hr.keep t) ((ha.product hc).keep t)
  exact ⟨Λ, t.trans f, hz⟩

theorem rounds (n : ℕ) (h : SectorDisplay k Γ r c w E M)
    (hn : SectorDisplay k Γ r c w E (fun b j => (M b j)ᴴ))
    (hp : SectorDisplay k Γ r a w E P) (hr : Copies k Γ r)
    (ha : Copies k Γ a) (hc : Copies k Γ c) (ho : ∀ b, Blocks (P b) 1)
    (hq : NoQ k Γ) (hs : ∀ b, Submodule.span ℂ (Set.range (M b)) = ⊤)
    (hu : ∀ b i, Remaining (M b) (P b i) n) :
    ∃ (Δ : Menu) (X : Type) (_ : Fintype X) (_ : DecidableEq X) (u : Bundle X)
      (V : ∀ b, X → Sq (D b)), Extends k Γ Δ ∧ Copies k Δ u ∧
        SectorDisplay k Δ r u w E V ∧ (∀ b, Blocks (V b) 1) ∧
        ∀ b x, ScaledFrame (V b x) (restrictTo (V b x) (M b)) := by
  induction n generalizing Γ I with
  | zero =>
    exact ⟨Γ, I, inferInstance, inferInstance, a, P, ⟨.start hc.over, List.Subset.refl _⟩, ha, hp, ho,
      h.terminal hn hp hr ha hc (fun b => (ho b).projection) hq hs hu⟩
  | succ n ih =>
    have hf (b : B) (i : I) : Blocks (nextBlock (M b) (P b i)) (P b i) := by
      obtain ⟨hf, hg⟩ := h.pin_both hn hp hr ha hc (fun b => (ho b).projection) b i
      exact next_blocks ((ho b).projection i) (hs b) (hf.gram_test hg hc hq)
    obtain ⟨Δ, f, hl⟩ := h.next hn hp hr ha hc (fun b => (ho b).projection) hs
    obtain ⟨Λ, X, d, p, u, V, t, hh⟩ :=
      ih (h.keep f) (hn.keep f) hl (hr.keep f) ((ha.product hc).keep f) (hc.keep f)
        (fun b => (ho b).subdivide (nextBlock (M b)) (hf b)) (hq.later f.reach)
        (fun b z => (hu b z.1).next (hf b z.1) z.2)
    exact ⟨Λ, X, d, p, u, V, f.trans t, hh⟩

theorem refine_all (h : SectorDisplay k Γ r c w E M)
    (hn : SectorDisplay k Γ r c w E (fun b j => (M b j)ᴴ))
    (hp : Exposed k Γ r w (fun b => (E b).repr 1)) (hr : Copies k Γ r) (hc : Copies k Γ c)
    (hq : NoQ k Γ) (hs : ∀ b, Submodule.span ℂ (Set.range (M b)) = ⊤) :
    ∃ (Δ : Menu) (X : Type) (_ : Fintype X) (_ : DecidableEq X) (u : Bundle X)
      (V : ∀ b, X → Sq (D b)), Extends k Γ Δ ∧ Copies k Δ u ∧
        SectorDisplay k Δ r u w E V ∧ (∀ b, Blocks (V b) 1) ∧
        ∀ b x, ScaledFrame (V b x) (restrictTo (V b x) (M b)) := by
  let n := ∑ b, Fintype.card (D b)
  let P (b : B) (_ : Unit) : Sq (D b) := 1
  have hu := Copies.empty hc.over
  have he : SectorDisplay k Γ r Bundle.empty w E P := hp.lift_left hu
  have hb (b : B) : Blocks (P b) 1 := by
    have ho : Projection (1 : Sq (D b)) := ⟨conjTranspose_one, Matrix.one_mul _⟩
    exact ⟨ho, fun _ => ho, fun _ => ho.idem, fun _ _ he => (he rfl).elim,
      Submodule.subset_span ⟨(), rfl⟩⟩
  apply h.rounds n hn he hr hu hc hb hq hs
  intro b i
  left
  rw [show P b i = 1 from rfl, Matrix.rank_one]
  exact Finset.single_le_sum (f := fun b => Fintype.card (D b)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ b)

end
end Holant.Measurement.SectorDisplay
