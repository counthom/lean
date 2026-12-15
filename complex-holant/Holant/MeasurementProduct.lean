import Holant.MeasurementFirst

/-!
# From two factors to measurements on a finite list

The input displays a spanning family and its proof adjoints on the first
factors. On the second factors it displays a single family presenting the
paired systems after restriction. The refinement, finite ray tests, product
and construction of the two measurements then use physical wires only.
-/

namespace Holant.Measurement
open Matrix
noncomputable section

variable {W B J I : Type} [Fintype W] [DecidableEq W]
  {k : Subfield ℂ} {Γ Δ : Menu} {w : Bundle W}

/-- The paired presentation before applying the commutator test. -/
def HasPaired (k : Subfield ℂ) (Γ : Menu) (w : Bundle W) : Prop :=
  ∃ (B : Type) (_ : Fintype B) (_ : Nonempty B)
    (D : B → Type) (_ : ∀ b, Fintype (D b)) (_ : ∀ b, DecidableEq (D b)) (_ : ∀ b, Nonempty (D b))
    (G : B → Type) (_ : ∀ b, Fintype (G b)) (_ : ∀ b, Group (G b))
    (S : Corners W D) (P : ∀ b, RaySystem (G b) (D b))
    (I : Type) (_ : Fintype I) (_ : DecidableEq I) (a : Bundle I) (F : I → Sq (W × W)),
    Exposed k Γ a (w ⊙ₕ w) F ∧ Copies k Γ a ∧ Presents F (S.paired P) ∧ ∑ b, S.into b 1 = 1

/-- The measured physical type, including the complete labels and the
two named matched spaces for the indicated code. -/
def Measured [Fintype J] [DecidableEq J] [Nonempty J] (k : Subfield ℂ) (Γ : Menu)
    (w : Bundle W) (v : J → J ⊕ J → ℤ) : Prop :=
  ∃ (B : Type) (_ : Fintype B) (_ : Nonempty B)
    (D : B → Type) (_ : ∀ b, Fintype (D b)) (_ : ∀ b, DecidableEq (D b)) (_ : ∀ b, Nonempty (D b))
    (G : B → Type) (_ : ∀ b, Fintype (G b)) (_ : ∀ b, CommGroup (G b))
    (S : Corners W D) (U : ∀ b, G b → RayMatrix (D b)), (∑ b, S.into b 1 = 1) ∧
      Corners.JointAt k Γ w S U v

theorem HasPaired.keep (h : HasPaired k Γ w) (t : Extends k Γ Δ) : HasPaired k Δ w := by
  obtain ⟨B, d, p, D, f, u, v, G, g, j, S, P, I, l, m, a, F, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨B, d, p, D, f, u, v, G, g, j, S, P, I, l, m, a, F, h₁.keep t, h₂.keep t, h₃, h₄⟩

namespace Corners
variable {D T H : B → Type} [Fintype B] [DecidableEq B] [Nonempty B]
  [∀ b, Fintype (D b)] [∀ b, DecidableEq (D b)] [∀ b, Nonempty (D b)]
  [∀ b, Fintype (T b)] [∀ b, DecidableEq (T b)] [∀ b, Nonempty (T b)]
  [∀ b, Fintype (H b)] [∀ b, Group (H b)]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c : Bundle J} {a : Bundle I} {r : Bundle B}
  (S : Corners W (fun b => D b × T b))
  {M : ∀ b, J → Sq (D b)} {Y : I → Sq (W × W)}

theorem both_factors (h : SectorDisplay k Γ r c w S.first M)
    (hn : SectorDisplay k Γ r c w S.first (fun b j => (M b j)ᴴ))
    (ht : Exposed k Γ r w (fun b => S.into b 1)) (hr : Copies k Γ r)
    (hc : Copies k Γ c) (hq : NoQ k Γ) (hk : ∀ z ∈ k, star z ∈ k)
    (hs : ∀ b, Submodule.span ℂ (Set.range (M b)) = ⊤)
    (Q : ∀ b, RaySystem (H b) (T b))
    (hy : Exposed k Γ a (w ⊙ₕ w) Y) (ha : Copies k Γ a)
    (hu : ∀ b, Presents (fun i => S.matchPair b * Y i) (S.rightPair Q b))
    (hf : ∑ b, S.into b 1 = 1) :
    ∃ Δ, Extends k Γ Δ ∧ HasPaired k Δ w := by
  obtain ⟨Δ, X, dx, px, u, P, hb, U, du, pu, nu, L, hl, he, G, g, f, R, t,
    hcop, _, _, hpair, hx⟩ := S.first_basis h hn ht hr hc hq hk hs
  have hh := S.refined_presents hb hl he Q hu
  let V (x : Pieces P) := U x × T x.1
  let A (x : Pieces P) := G x × H x.1
  let F : Corners W V := S.refined hb hl he
  let R' (x : Pieces P) : RaySystem (A x) (V x) := (R x).product (Q x.1)
  have hz : Nonempty (Pieces P) := by
    obtain ⟨b⟩ := ‹Nonempty B›
    obtain ⟨x⟩ := (hb b).active_nonempty
    exact ⟨⟨b, x⟩⟩
  have hv := (S.refined hb hl he).present_product (G := G) (H := fun x => H x.1)
    R (fun x => Q x.1) hx hh
  refine ⟨Δ, t, Pieces P, inferInstance, hz, V, inferInstance, inferInstance, inferInstance,
    A, inferInstance, inferInstance, F, R', (B × X × J × J) × I, inferInstance, inferInstance,
    (r ⊙ₕ u ⊙ₕ c ⊙ₕ c) ⊙ₕ a, _, hpair.product (hy.keep t), hcop.product (ha.keep t), hv, ?_⟩
  exact (S.refined_total hb hl he).trans hf

end Corners

theorem measure_paired_list {T : Type} [Fintype T] {W : T → Type}
    [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] {w : ∀ i, Bundle (W i)}
    (h : ∀ i, HasPaired k Γ (w i)) (hg : Γ.over k) (hq : NoQ k Γ)
    (hk : ∀ z ∈ k, star z ∈ k) :
    ∃ (N : ℕ) (_ : Nonempty (Index (2 * N)))
      (v : Index (2 * N) → Index (2 * N) ⊕ Index (2 * N) → ℤ) (Δ : Menu),
      0 < N ∧ Fintype.card (Index (2 * N) ⊕ Index (2 * N)) = 16 * N ∧
      IntegerRows (2 * N) v ∧ Extends k Γ Δ ∧ ∀ i, Measured k Δ (w i) v := by
  unfold HasPaired at h
  choose B d p D f u z G g j S P I l m a F h₁ h₂ h₃ h₄ using h
  obtain ⟨N, hN, v, Δ, hn, hm, hv, _, t, hh⟩ := uniform_joint S P h₁ h₂ hg hq hk h₃ h₄
  refine ⟨N, hN, v, Δ, hn, hm, hv, t, fun i => ?_⟩
  obtain ⟨cg, _, hc⟩ := hh i
  exact ⟨B i, d i, p i, D i, f i, u i, z i, G i, g i, cg, S i, fun b => (P i b).U, h₄ i, hc⟩

end
end Holant.Measurement
