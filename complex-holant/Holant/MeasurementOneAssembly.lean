import Holant.MeasurementPairSystem

/-!
# The one-copy basis from actual exposed letters

The terminal blocks and the paired family on all of them are exposed
together. On any nonzero block an image frame and its adjoint can be
named, and the compressed paired family has exactly the values prescribed
by a normalized projective system, ignoring zero. No choice of a matrix
basis is used as a diagram operation.
-/

namespace Holant.Measurement
open Matrix
noncomputable section

variable {J D : Type} [Fintype J] [DecidableEq J] [Fintype D] [DecidableEq D]
variable {k : Subfield ℂ} {Γ : Menu} {c : Bundle J} {b : Bundle D} {M : J → Sq D}

/-- Pin only the current block. The two old letter labels remain free. -/
def RaysOnImage (k : Subfield ℂ) (Γ : Menu) (c : Bundle J) (b : Bundle D)
    (P : Sq D) (M : J → Sq D) : Prop :=
  ∃ (Δ : Menu) (B : Type) (_ : Fintype B) (_ : DecidableEq B) (_ : Nonempty B)
    (u : Bundle B) (E : Matrix D B ℂ),
    Extends k Γ Δ ∧ Frame E ∧ E * Eᴴ = P ∧
    HasMap k Δ b u E ∧ HasMap k Δ u b Eᴴ ∧
    Exposed k Δ (c ⊙ₕ c) u (lettersIn E P M) ∧
    Exposed k Δ (c ⊙ₕ c) (u ⊙ₕ u) (gatesIn E P M) ∧
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (R : RaySystem G B),
      Set.range (gatesIn E P M) \ {0} = Set.range (fun g => gateOf (R.U g))

theorem ScaledFrame.exposed_system [IsAlgClosed k] {P : Sq D}
    (h : ScaledFrame P M) (hn : P ≠ 0) (hp : Has k Γ b P)
    (hc : Copies k Γ c) (hq : NoQ k Γ) (hk : ∀ z ∈ k, star z ∈ k)
    (hl : Exposed k Γ (c ⊙ₕ c) b (pairEntry P M)) :
    RaysOnImage k Γ c b P M := by
  classical
  have ho : OrthProj P := ⟨h.hermitian, h.idem⟩
  obtain ⟨B, inst, hb, E, Δ, u, he, hr, e, hf, hg⟩ :=
    Extends.imageFrame hc.over hp ho hn
  have ht : Exposed k Δ (c ⊙ₕ c) u (lettersIn E P M) := (hl.keep e).compress hf hg
  have hcop := (hc.product hc).keep e
  have hw := ht.word_tests_spanning hcop (hq.later e.reach) hk
    (h.letter_identity hn he hr) (h.letter_span hn he hr)
  exact ⟨Δ, B, inst, inferInstance, hb, u, E, e, he, hr, hf, hg, ht,
    ht.tensor ht.swap_labels hcop, h.system_of_letters hn he hr hw⟩

/-- Lemma 12.2 on a full matrix factor in the Hilbert frame. The inputs are
the spanning family, the jointly exposed adjoints and the menu exclusion.
The statement retains all unused labels and repetitions. -/
theorem one_copy_basis [IsAlgClosed k] (h : Exposed k Γ c b M)
    (ha : Exposed k Γ c b (fun j => (M j)ᴴ)) (hc : Copies k Γ c)
    (hq : NoQ k Γ) (hk : ∀ z ∈ k, star z ∈ k) (hs : Submodule.span ℂ (Set.range M) = ⊤) :
    ∃ (Δ : Menu) (L : Type) (_ : Fintype L) (_ : DecidableEq L)
      (u : Bundle L) (P : L → Sq D),
      Extends k Γ Δ ∧ Copies k Δ u ∧ Exposed k Δ u b P ∧ Blocks P 1 ∧
      Exposed k Δ (u ⊙ₕ c ⊙ₕ c) b (pairList P M) ∧
      Exposed k Δ (u ⊙ₕ c ⊙ₕ c) (b ⊙ₕ b) (pairExchange P M) ∧
      ∀ l, P l ≠ 0 → RaysOnImage k Δ c b (P l) (restrictTo (P l) M) := by
  obtain ⟨Δ, L, inst, dec, u, P, e, hd, hp, hb, hh⟩ :=
    h.refine_one_copy ha hc hq hs
  obtain ⟨Λ, f, hl, ht⟩ := (h.keep e).expose_pairs (ha.keep e) hp (hc.keep e)
    hd hb.projection
  have he := e.trans f
  refine ⟨Λ, L, inst, dec, u, P, he, hd.keep f, hp.keep f, hb, hl, ht, fun l hn => ?_⟩
  exact (hh l).exposed_system hn ((hp.keep f).pin (hd.keep f) l) (hc.keep he)
    (hq.later he.reach) hk (hl.pin_first (hd.keep f) l)

end
end Holant.Measurement
