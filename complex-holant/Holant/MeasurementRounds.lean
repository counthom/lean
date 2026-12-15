import Holant.MeasurementStep
import Holant.MeasurementPairs

/-!
# Simultaneous one-copy refinement with all labels exposed

All rounds use the same old family. The fresh label of each round is
an independent copy of the old one. The final tuple remains a bundle of
the original slots. Zero values and repetitions are retained.
-/

namespace Holant.Measurement
open Matrix
noncomputable section

variable {I J D : Type} {k : Subfield ℂ} {Γ : Menu}
variable {a : Bundle I} {c : Bundle J} {b : Bundle D}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype D] [DecidableEq D]
variable {P : I → Sq D} {M : J → Sq D}

/-- The degree of freedom left after each fixed-depth simultaneous round. -/
def Remaining (M : J → Sq D) (A : Sq D) (r : ℕ) : Prop :=
  A.rank ≤ r ∨ Corner.Unchanged A (restrictTo A M)

omit [DecidableEq J] in
theorem Remaining.next {A : Sq D} {r : ℕ} (h : Remaining M A (r + 1))
    (hf : Blocks (nextBlock M A) A) (j : J) :
    Remaining M (nextBlock M A j) r := by
  by_cases he : nextBlock M A j = A
  · rw [he]
    exact Or.inr (hf.no_split j he)
  · left
    rcases h with hr | hs
    · exact Nat.le_of_lt_succ (lt_of_lt_of_le
        (hf.root.rank_lt (hf.projection j) (hf.supported j) he) hr)
    · have hz : nextBlock M A j = 0 := (hs j).resolve_right he
      rw [hz, Matrix.rank_zero]
      exact Nat.zero_le _

namespace Exposed

theorem terminal_frame {A : Sq D} (h : Exposed k Γ c b M)
    (ha : Exposed k Γ c b (fun j => (M j)ᴴ)) (hc : Copies k Γ c)
    (hq : NoQ k Γ) (hs : Submodule.span ℂ (Set.range M) = ⊤)
    (hp : Has k Γ b A) (ho : Projection A) (hr : Remaining M A 0) :
    ScaledFrame A (restrictTo A M) := by
  obtain ⟨hg, hg'⟩ := h.restrict_fixed ha hp hc ho
  have ht := hg.gram_test hg' hc hq
  have ht' := hg'.gram_test (by simpa only [conjTranspose_conjTranspose] using hg) hc hq
  have he : Corner.Unchanged A (restrictTo A M) := by
    rcases hr with hz | he
    · have h0 := ho.zero_of_rank_zero (Nat.eq_zero_of_le_zero hz)
      intro j
      left
      have hh := (next_blocks ho hs ht).supported j
      exact hh.symm.trans (by rw [h0, Matrix.mul_zero])
    · exact he
  exact ⟨ho.corner hs, (ho.corner hs).unchanged_scalar ht ht' he⟩

/-- Iterate a bounded number of rounds, including all branches at each level. -/
theorem run_rounds (r : ℕ) (h : Exposed k Γ c b M)
    (ha : Exposed k Γ c b (fun j => (M j)ᴴ)) (hc : Copies k Γ c)
    (hq : NoQ k Γ) (hs : Submodule.span ℂ (Set.range M) = ⊤)
    (hp : Exposed k Γ a b P) (hd : Copies k Γ a) (ho : Blocks P 1)
    (hr : ∀ i, Remaining M (P i) r) :
    ∃ (Δ : Menu) (L : Type) (_ : Fintype L) (_ : DecidableEq L)
      (u : Bundle L) (Q : L → Sq D),
      Extends k Γ Δ ∧ Copies k Δ u ∧ Exposed k Δ u b Q ∧ Blocks Q 1 ∧
      ∀ l, ScaledFrame (Q l) (restrictTo (Q l) M) := by
  induction r generalizing Γ I with
  | zero =>
    exact ⟨Γ, I, inferInstance, inferInstance, a, P, ⟨.start hc.over, List.Subset.refl _⟩,
      hd, hp, ho, fun i => h.terminal_frame ha hc hq hs (hp.pin hd i) (ho.projection i) (hr i)⟩
  | succ r ih =>
    have hf (i : I) : Blocks (nextBlock M (P i)) (P i) := by
      obtain ⟨hg, hg'⟩ := h.restrict_fixed ha (hp.pin hd i) hc (ho.projection i)
      exact next_blocks (ho.projection i) hs (hg.gram_test hg' hc hq)
    obtain ⟨Δ, e, ht⟩ := h.next_round ha hp hc hd ho.projection hs
    obtain ⟨Λ, L, inst, dec, u, Q, f, hh⟩ :=
      ih (h.keep e) (ha.keep e) (hc.keep e) (hq.later e.reach)
        ht ((hd.product hc).keep e) (ho.subdivide (nextBlock M) hf)
        (fun s => (hr s.1).next (hf s.1) s.2)
    exact ⟨Λ, L, inst, dec, u, Q, e.trans f, hh⟩

theorem refine_one_copy (h : Exposed k Γ c b M)
    (ha : Exposed k Γ c b (fun j => (M j)ᴴ)) (hc : Copies k Γ c)
    (hq : NoQ k Γ) (hs : Submodule.span ℂ (Set.range M) = ⊤) :
    ∃ (Δ : Menu) (L : Type) (_ : Fintype L) (_ : DecidableEq L)
      (u : Bundle L) (Q : L → Sq D),
      Extends k Γ Δ ∧ Copies k Δ u ∧ Exposed k Δ u b Q ∧ Blocks Q 1 ∧
      ∀ l, ScaledFrame (Q l) (restrictTo (Q l) M) := by
  obtain ⟨Δ, e, hi⟩ := h.identity_from_span ha hc hs
  have ho : Projection (1 : Sq D) := ⟨conjTranspose_one, Matrix.one_mul _⟩
  have hb : Blocks (fun _ : Unit => (1 : Sq D)) 1 :=
    ⟨ho, fun _ => ho, fun _ => ho.idem, fun _ _ he => (he rfl).elim,
      Submodule.subset_span ⟨(), rfl⟩⟩
  obtain ⟨Λ, L, inst, dec, u, Q, f, hh⟩ :=
    run_rounds (Fintype.card D) (h.keep e) (ha.keep e) (hc.keep e)
      (hq.later e.reach) hs (constant hi) (Copies.empty e.over) hb
      (fun _ => Or.inl (le_of_eq Matrix.rank_one))
  exact ⟨Λ, L, inst, dec, u, Q, e.trans f, hh⟩

end Exposed
end
end Holant.Measurement
