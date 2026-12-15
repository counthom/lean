import Holant.MeasurementBlockLetters
import Holant.MeasurementSecond

/-!
# The second basis lemma in variable sectors

The hypotheses give the sector projections, the partial exchange of first
factors and the central matrix-space projections with spectator identity.
The ray conclusion includes a physical family on two copies, valid in
all sectors at once. The classical labels may have zero or repeated values.
-/

namespace Holant.Measurement.Corners
open Matrix
noncomputable section

variable {W B I : Type} {D T G : B → Type}
  [Fintype W] [∀ b, Fintype (D b)] [∀ b, DecidableEq (D b)] [∀ b, Nonempty (D b)]
  [∀ b, Fintype (T b)] [∀ b, DecidableEq (T b)] [∀ b, Nonempty (T b)]
  (S : Corners W (fun b => D b × T b))
  {P : ∀ b, I → Super (T b) (T b)}

omit [∀ b, Nonempty (T b)] in
theorem right_presentation [∀ b, Fintype (G b)] [∀ b, Group (G b)]
    (Q : ∀ b, RaySystem (G b) (T b))
    (h : ∀ b, Presents (scaledPairs (P b)) (fun g => gateOf ((Q b).U g))) (b : B) :
    Presents (fun z : B × I => S.matchPair b *
      (S.secondPair z.1).repr (scaledPairs (P z.1) z.2)) (S.rightPair Q b) := by
  have he (g : G b) :
      (S.secondPair b).repr (gateOf ((Q b).U g)) = S.rightPair Q b g := by
    rw [gateOf, S.secondPair_kron, rightPair]
  constructor
  · rintro ⟨c, i⟩
    by_cases hbc : b = c
    · subst c
      rw [S.secondPair_match]
      rcases (h b).valid i with hz | ⟨g, hg⟩
      · exact Or.inl (by rw [hz, map_zero])
      · exact Or.inr ⟨g, by rw [hg, he]⟩
    · exact Or.inl (S.secondPair_other hbc _)
  · intro g
    obtain ⟨i, hi⟩ := (h b).full g
    exact ⟨(b, i), by rw [S.secondPair_match, hi, he]⟩

variable [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]
  {k : Subfield ℂ} {Γ : Menu} {a : Bundle I} {w : Bundle W} {r : Bundle B}

theorem second_basis (h : SectorDisplay k Γ r a (ends w) S.secondCode P)
    (ht : Exposed k Γ r w (fun b => S.into b 1)) (hx : Exposed k Γ r (w ⊙ₕ w) S.partialSwap)
    (hr : Copies k Γ r) (ha : Copies k Γ a) (hq : NoQ k Γ) (hk : ∀ z ∈ k, star z ∈ k)
    (hp : ∀ b, BlockLetters (P b)) :
    (∀ b i, P b i ≠ 0 → (P b i).rank = 1) ∧
    ∃ (Δ : Menu) (H : B → Type) (_ : ∀ b, Group (H b)) (_ : ∀ b, Fintype (H b))
      (Q : ∀ b, RaySystem (H b) (T b)) (Y : B × I → Sq (W × W)),
      Extends k Γ Δ ∧ (∀ b g, (((Q b).U g)⁻¹).val = ((Q b).U g).valᴴ) ∧
      Exposed k Δ (r ⊙ₕ a) (w ⊙ₕ w) Y ∧
      ∀ b, Presents (fun i => S.matchPair b * Y i) (S.rightPair Q b) := by
  have hf := S.display_pairs h hx hr ha
  obtain ⟨hl, hm⟩ := S.display_orders hf (fun b i => (hp b).hermitian i)
  have he := fun b => (hp b).basis (hl.pin hr b) (hm.pin hr b) ha hq hk
  choose H j g Q hu hu' using fun b => (he b).2
  obtain ⟨Δ, t, hd⟩ := S.second_dimension ht hx hr
  have hy := S.scale_pairs (hf.keep t) hd (hr.keep t) (ha.keep t)
  exact ⟨fun b => (he b).1, Δ, H, j, g, Q, _, t, hu, hy, S.right_presentation Q hu'⟩

end
end Holant.Measurement.Corners
