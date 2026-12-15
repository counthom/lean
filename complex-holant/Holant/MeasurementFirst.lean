import Holant.MeasurementLiftLetters

/-!
# The first-factor basis lemma with spectators

The input family spans each matrix algebra after restriction to the old
sector. The adjoints are displayed in the same trace coordinates. The
conclusion includes one joint physical family of paired letters supported
on the distinct refined sectors, with a full projective ray group there.
-/

namespace Holant.Measurement.Corners
open Matrix
open scoped Kronecker
noncomputable section

variable {W B I J : Type} {D T : B → Type}
  [Fintype W] [∀ b, Fintype (D b)] [∀ b, DecidableEq (D b)]
  [∀ b, Fintype (T b)] [∀ b, DecidableEq (T b)] [∀ b, Nonempty (T b)]
  [Fintype B] [DecidableEq B] [Fintype J] [DecidableEq J]
  {k : Subfield ℂ} {Γ : Menu} {a : Bundle I} {c : Bundle J} {w : Bundle W} {r : Bundle B}
  (S : Corners W (fun b => D b × T b))
  {M : ∀ b, J → Sq (D b)}

def first (b : B) : TraceEmbedding (D b) W :=
  (S.embedding b).after (TraceEmbedding.spectator (T b))

omit [Fintype B] [DecidableEq B] in
theorem first_one (b : B) : (S.first b).repr 1 = S.into b 1 := by
  change S.into b ((1 : Sq (D b)) ⊗ₖ 1) = _
  rw [one_kronecker_one]

section Active
variable [Fintype I] [DecidableEq I] {P : ∀ b, I → Sq (D b)} (hp : ∀ b, Blocks (P b) 1)
  {U : Pieces P → Type} [∀ x, Fintype (U x)] [∀ x, DecidableEq (U x)] [∀ x, Nonempty (U x)]
  {L : ∀ x : Pieces P, Matrix (D x.1) (U x) ℂ}
  (hf : ∀ x, Frame (L x)) (he : ∀ x, L x * (L x)ᴴ = x.2.val)

theorem active_system (hl : SectorDisplay k Γ r (a ⊙ₕ c ⊙ₕ c) w S.first
      (fun b => pairList (P b) (M b)))
    (hr : Copies k Γ r) (ha : Copies k Γ a) (hc : Copies k Γ c) (hq : NoQ k Γ)
    (hk : ∀ z ∈ k, star z ∈ k) (hm : ∀ b i, ScaledFrame (P b i) (restrictTo (P b i) (M b)))
    (x : Pieces P) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (R : RaySystem G (U x)),
      Presents (displayedEntry (S.first x.1) x.2.val (restrictTo x.2.val (M x.1)))
        (fun g => (S.refined hp hf he).into x ((R.U g).val ⊗ₖ 1) ⊗ₖ
          (S.refined hp hf he).into x (((R.U g)⁻¹).val ⊗ₖ 1)) := by
  have hh : Displays k Γ (c ⊙ₕ c) w (S.first x.1)
      (pairEntry x.2.val (restrictTo x.2.val (M x.1))) := by
    rw [← x.2.at_index]
    exact Exposed.pin_first (hl.pin hr x.1) ha x.2.index
  have h₀ : ScaledFrame x.2.val (restrictTo x.2.val (M x.1)) := by
    rw [← x.2.at_index]
    exact hm _ _
  obtain ⟨G, g, f, R, hu⟩ := h₀.displayed_system x.2.nonzero (hf x) (he x) hh hc hq hk
  refine ⟨G, g, f, R, ?_⟩
  simp only [S.refined_into]
  exact hu

theorem first_system (hl : SectorDisplay k Γ r (a ⊙ₕ c ⊙ₕ c) w S.first
      (fun b => pairList (P b) (M b)))
    (hr : Copies k Γ r) (ha : Copies k Γ a) (hc : Copies k Γ c) (hq : NoQ k Γ)
    (hk : ∀ z ∈ k, star z ∈ k) (hm : ∀ b i, ScaledFrame (P b i) (restrictTo (P b i) (M b))) :
    ∃ (G : Pieces P → Type) (_ : ∀ x, Group (G x)) (_ : ∀ x, Fintype (G x))
      (R : ∀ x, RaySystem (G x) (U x)),
      Presents (displayedPairs S.first P M) ((S.refined hp hf he).leftPair R) := by
  choose G g f R hu using S.active_system hp hf he hl hr ha hc hq hk hm
  refine ⟨G, g, f, R, ?_⟩
  constructor
  · rintro ⟨b, i, z⟩
    by_cases hz : P b i = 0
    · left
      simp [displayedPairs, pairList, pairEntry, restrictTo, hz]
    · let x : Pieces P := ⟨b, P b i, ⟨i, rfl⟩, hz⟩
      rcases (hu x).valid z with h₀|⟨t, h₁⟩
      · exact Or.inl h₀
      · exact Or.inr ⟨⟨x, t⟩, h₁⟩
  · rintro ⟨x, t⟩
    obtain ⟨z, hz⟩ := (hu x).full t
    refine ⟨(x.1, x.2.index, z), ?_⟩
    change displayedEntry (S.first x.1) (P x.1 x.2.index)
      (restrictTo (P x.1 x.2.index) (M x.1)) z = _
    rw [x.2.at_index]
    exact hz

end Active

variable [DecidableEq W]

theorem first_basis (h : SectorDisplay k Γ r c w S.first M)
    (hn : SectorDisplay k Γ r c w S.first (fun b j => (M b j)ᴴ))
    (ht : Exposed k Γ r w (fun b => S.into b 1)) (hr : Copies k Γ r)
    (hc : Copies k Γ c) (hq : NoQ k Γ) (hk : ∀ z ∈ k, star z ∈ k)
    (hs : ∀ b, Submodule.span ℂ (Set.range (M b)) = ⊤) :
    ∃ (Δ : Menu) (I : Type) (_ : Fintype I) (_ : DecidableEq I) (a : Bundle I)
      (P : ∀ b, I → Sq (D b)) (hp : ∀ b, Blocks (P b) 1)
      (U : Pieces P → Type) (_ : ∀ x, Fintype (U x)) (_ : ∀ x, DecidableEq (U x))
      (_ : ∀ x, Nonempty (U x)) (L : ∀ x : Pieces P, Matrix (D x.1) (U x) ℂ)
      (hf : ∀ x, Frame (L x)) (he : ∀ x, L x * (L x)ᴴ = x.2.val)
      (G : Pieces P → Type) (_ : ∀ x, Group (G x)) (_ : ∀ x, Fintype (G x))
      (R : ∀ x, RaySystem (G x) (U x)),
      Extends k Γ Δ ∧ Copies k Δ (r ⊙ₕ a ⊙ₕ c ⊙ₕ c) ∧ SectorDisplay k Δ r a w S.first P ∧
        SectorDisplay k Δ r (a ⊙ₕ c ⊙ₕ c) w S.first (fun b => pairList (P b) (M b)) ∧
        Exposed k Δ (r ⊙ₕ a ⊙ₕ c ⊙ₕ c) (w ⊙ₕ w) (displayedPairs S.first P M) ∧
        Presents (displayedPairs S.first P M) ((S.refined hp hf he).leftPair R) := by
  classical
  have h₀ : Exposed k Γ r w (fun b => (S.first b).repr 1) := by
    simp_rw [S.first_one]
    exact ht
  obtain ⟨Δ, I, d, p, a, P, t, ha, hp, hb, hm, hl, hy⟩ :=
    h.refine_and_pair hn h₀ hr hc hq hs
  choose U u z L hf he using fun x : Pieces P => (hb x.1).active_frame x.2
  let v : ∀ x, DecidableEq (U x) := fun _ => Classical.typeDecidableEq _
  obtain ⟨G, g, f, R, hu⟩ := S.first_system hb hf he hl (hr.keep t) ha (hc.keep t)
    (hq.later t.reach) hk hm
  have hx := (hr.keep t).product (ha.product ((hc.product hc).keep t))
  exact ⟨Δ, I, d, p, a, P, hb, U, u, v, z, L, hf, he, G, g, f, R, t, hx, hp, hl, hy, hu⟩

end
end Holant.Measurement.Corners
