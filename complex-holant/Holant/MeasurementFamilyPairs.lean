import Holant.MeasurementFamilyRounds

/-!
# Paired letters in the original physical coordinates

The spectator factor cancels from the trace ratio for the supported
inverse. Both old letters, the current block and the original sector
remain free throughout the construction.
-/

namespace Holant.Measurement
open Matrix
open scoped Kronecker
noncomputable section

variable {W B I J : Type} {D : B → Type} [Fintype W] [∀ b, Fintype (D b)]
  {k : Subfield ℂ} {Γ : Menu} {a : Bundle I} {c : Bundle J} {w : Bundle W} {r : Bundle B}

theorem TraceEmbedding.read_inverse {V : Type} [Fintype V] (E : TraceEmbedding V W)
    (P X : Sq V) :
    E.repr (readInverse P X) =
      (E.repr P).trace • ((E.repr Xᴴ * E.repr X).trace⁻¹ • E.repr Xᴴ) := by
  rw [readInverse, map_smul, ← E.mul, smul_smul, ← div_eq_mul_inv, E.trace, E.trace,
    mul_div_mul_left _ _ E.copies_ne_zero]

def displayedPairs (E : ∀ b, TraceEmbedding (D b) W)
    (P : ∀ b, I → Sq (D b)) (M : ∀ b, J → Sq (D b)) (z : B × I × J × J) : Sq (W × W) :=
  (E z.1).repr (pairList (P z.1) (M z.1) z.2) ⊗ₖ
    (E z.1).repr (pairList (P z.1) (M z.1) (z.2.1, z.2.2.swap))

namespace SectorDisplay
variable [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {E : ∀ b, TraceEmbedding (D b) W} {P X : ∀ b, I → Sq (D b)} {M : ∀ b, J → Sq (D b)}

theorem inverse (h : SectorDisplay k Γ r a w E X)
    (hn : SectorDisplay k Γ r a w E (fun b i => (X b i)ᴴ))
    (hp : SectorDisplay k Γ r a w E P) (hr : Copies k Γ r) (ha : Copies k Γ a) :
    ∃ Δ, Extends k Γ Δ ∧ SectorDisplay k Δ r a w E
      (fun b i => readInverse (P b i) (X b i)) := by
  have hc := hr.product ha
  have hh := (Exposed.mul hn h hc).trace
  obtain ⟨Δ, t, ht⟩ := hc.reweight hh invMonoidWithZeroHom (fun _ hz => k.inv_mem hz)
  have he := ((Exposed.keep hn t).weight (hc.keep t) ht).weight (hc.keep t)
    (Exposed.keep hp t).trace
  refine ⟨Δ, t, ?_⟩
  simp only [SectorDisplay, TraceEmbedding.read_inverse]
  exact he

theorem pairs (h : SectorDisplay k Γ r c w E M)
    (hn : SectorDisplay k Γ r c w E (fun b j => (M b j)ᴴ))
    (hp : SectorDisplay k Γ r a w E P) (hr : Copies k Γ r)
    (ha : Copies k Γ a) (hc : Copies k Γ c) (ho : ∀ b i, Projection (P b i)) :
    ∃ Δ, Extends k Γ Δ ∧
      SectorDisplay k Δ r (a ⊙ₕ c ⊙ₕ c) w E (fun b => pairList (P b) (M b)) ∧
      Exposed k Δ (r ⊙ₕ a ⊙ₕ c ⊙ₕ c) (w ⊙ₕ w) (displayedPairs E P M) := by
  obtain ⟨hf, hg⟩ := h.restrict_both hn hp hr ha hc ho
  obtain ⟨Δ, t, hi⟩ := hf.inverse hg (hp.append hc) hr (ha.product hc)
  let R (b : B) (x : I × J) := readInverse (P b x.1) (restricted (P b) (M b) x)
  have ht := hc.keep t
  have hl : SectorDisplay k Δ r (a ⊙ₕ c ⊙ₕ c) w E (fun b x => R b (x.1,x.2.1)) :=
    Exposed.on_labels (hi.append ht) (.prod (.refl _) (.symm (.assoc _ _ _)))
  have hy : SectorDisplay k Δ r (a ⊙ₕ c ⊙ₕ c) w E
      (fun b x => restricted (P b) (M b) (x.1, x.2.2)) :=
    Exposed.on_labels ((hf.keep t).append ht)
      (.prod (.refl _) ((Bundle.Perm.prod (.refl a) (.comm c c)).trans (.symm (.assoc _ _ _))))
  have hx := (ha.product (hc.product hc)).keep t
  have he : SectorDisplay k Δ r (a ⊙ₕ c ⊙ₕ c) w E (fun b => pairList (P b) (M b)) :=
    hl.mul hy (hr.keep t) hx
  have hw := Exposed.on_labels he (.prod (.refl r) (.prod (.refl a) (.comm c c)))
  exact ⟨Δ, t, he, Exposed.tensor he hw ((hr.keep t).product hx)⟩

variable [DecidableEq W] [∀ b, DecidableEq (D b)]

theorem refine_and_pair (h : SectorDisplay k Γ r c w E M)
    (hn : SectorDisplay k Γ r c w E (fun b j => (M b j)ᴴ))
    (hp : Exposed k Γ r w (fun b => (E b).repr 1)) (hr : Copies k Γ r)
    (hc : Copies k Γ c) (hq : NoQ k Γ) (hs : ∀ b, Submodule.span ℂ (Set.range (M b)) = ⊤) :
    ∃ (Δ : Menu) (X : Type) (_ : Fintype X) (_ : DecidableEq X) (u : Bundle X)
      (V : ∀ b, X → Sq (D b)), Extends k Γ Δ ∧ Copies k Δ u ∧
        SectorDisplay k Δ r u w E V ∧ (∀ b, Blocks (V b) 1) ∧
        (∀ b x, ScaledFrame (V b x) (restrictTo (V b x) (M b))) ∧
        SectorDisplay k Δ r (u ⊙ₕ c ⊙ₕ c) w E (fun b => pairList (V b) (M b)) ∧
        Exposed k Δ (r ⊙ₕ u ⊙ₕ c ⊙ₕ c) (w ⊙ₕ w) (displayedPairs E V M) := by
  obtain ⟨Δ, X, d, p, u, V, t, hu, hv, hb, hf⟩ := h.refine_all hn hp hr hc hq hs
  obtain ⟨Λ, f, hl, hy⟩ := (h.keep t).pairs (hn.keep t) hv (hr.keep t) hu (hc.keep t)
    (fun b => (hb b).projection)
  exact ⟨Λ, X, d, p, u, V, t.trans f, hu.keep f, hv.keep f, hb, hf, hl, hy⟩

end SectorDisplay
end
end Holant.Measurement
