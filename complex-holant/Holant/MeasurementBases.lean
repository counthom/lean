import Holant.MeasurementProduct
import Holant.MeasurementSecondBasis

/-!
# Joint measurements from the two factor decompositions

Every physical type may have different sector labels, dimensions and
spanning families. The proof uses a single extension and a single code.
Only the first factor requires a displayed adjoint family. The second
gets its proof adjoints from permutations of the exposed projections.
-/

namespace Holant.Measurement
open Matrix
noncomputable section

variable {W : Type} [Fintype W] [DecidableEq W] {k : Subfield ℂ} {Γ Δ : Menu} {w : Bundle W}

/-- Joint data at the input to the two basis lemmas. -/
def HasFactors (k : Subfield ℂ) (Γ : Menu) (w : Bundle W) : Prop :=
  ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B) (_ : Nonempty B)
    (D T : B → Type) (_ : ∀ b, Fintype (D b)) (_ : ∀ b, DecidableEq (D b)) (_ : ∀ b, Nonempty (D b))
    (_ : ∀ b, Fintype (T b)) (_ : ∀ b, DecidableEq (T b)) (_ : ∀ b, Nonempty (T b))
    (S : Corners W (fun b => D b × T b))
    (J I : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Fintype I) (_ : DecidableEq I)
    (r : Bundle B) (c : Bundle J) (a : Bundle I) (M : ∀ b, J → Sq (D b))
    (P : ∀ b, I → Super (T b) (T b)),
    Copies k Γ r ∧ Copies k Γ c ∧ Copies k Γ a ∧
    Exposed k Γ r w (fun b => S.into b 1) ∧ (∑ b, S.into b 1 = 1) ∧
    Exposed k Γ r (w ⊙ₕ w) S.partialSwap ∧
    SectorDisplay k Γ r c w S.first M ∧
    SectorDisplay k Γ r c w S.first (fun b j => (M b j)ᴴ) ∧
    (∀ b, Submodule.span ℂ (Set.range (M b)) = ⊤) ∧
    SectorDisplay k Γ r a (ends w) S.secondCode P ∧ ∀ b, BlockLetters (P b)

theorem HasFactors.keep (h : HasFactors k Γ w) (t : Extends k Γ Δ) : HasFactors k Δ w := by
  obtain ⟨B, f, u, n, D, T, fd, ud, nd, ft, ut, nt, S, J, I, fj, uj, fi, ui,
    r, c, a, M, P, hr, hc, ha, ht, hf, hx, hm, hn, hs, hp, hb⟩ := h
  exact ⟨B, f, u, n, D, T, fd, ud, nd, ft, ut, nt, S, J, I, fj, uj, fi, ui,
    r, c, a, M, P, hr.keep t, hc.keep t, ha.keep t, ht.keep t, hf, hx.keep t,
    hm.keep t, hn.keep t, hs, hp.keep t, hb⟩

theorem HasFactors.paired (h : HasFactors k Γ w) (hq : NoQ k Γ) (hk : ∀ z ∈ k, star z ∈ k) :
    ∃ Δ, Extends k Γ Δ ∧ HasPaired k Δ w := by
  obtain ⟨B, f, u, n, D, T, fd, ud, nd, ft, ut, nt, S, J, I, fj, uj, fi, ui,
    r, c, a, M, P, hr, hc, ha, ht, hf, hx, hm, hn, hs, hp, hb⟩ := h
  obtain ⟨_, Λ, H, j, g, Q, Y, t, _, hy, hu⟩ := S.second_basis hp ht hx hr ha hq hk hb
  obtain ⟨Δ, t', hd⟩ := S.both_factors (hm.keep t) (hn.keep t) (ht.keep t) (hr.keep t)
    (hc.keep t) (hq.later t.reach) hk hs Q hy ((hr.product ha).keep t) hu hf
  exact ⟨Δ, t.trans t', hd⟩

theorem measure_factor_list {T : Type} [Fintype T] {W : T → Type}
    [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] {w : ∀ i, Bundle (W i)}
    (h : ∀ i, HasFactors k Γ (w i)) (hg : Γ.over k) (hq : NoQ k Γ)
    (hk : ∀ z ∈ k, star z ∈ k) :
    ∃ (N : ℕ) (_ : Nonempty (Index (2 * N)))
      (v : Index (2 * N) → Index (2 * N) ⊕ Index (2 * N) → ℤ) (Δ : Menu),
      0 < N ∧ Fintype.card (Index (2 * N) ⊕ Index (2 * N)) = 16 * N ∧
      IntegerRows (2 * N) v ∧ Extends k Γ Δ ∧ ∀ i, Measured k Δ (w i) v := by
  obtain ⟨Λ, t, hp⟩ := finite_extensions hg (fun i Θ => HasPaired k Θ (w i))
    (fun _ _ _ a b => a.keep b)
    (fun i _ s => ((h i).keep s).paired (hq.later s.reach) hk)
  obtain ⟨N, f, v, Δ, hn, hm, hv, u, hh⟩ :=
    measure_paired_list hp t.over (hq.later t.reach) hk
  exact ⟨N, f, v, Δ, hn, hm, hv, t.trans u, hh⟩

end
end Holant.Measurement
