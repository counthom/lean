import Holant.SectorAssembly

/-!
# Realizing the normalized reversed products sector by sector

The sum uses equal labels. The final family retains both, independently.
All inverses are taken on supported images by the power rule.
-/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Measurement Reversed Residual

variable {Γ : Menu} {A I B D : Type} {V : I → Type} [Fintype A] [∀ t, Fintype (V t)]
  [∀ t, DecidableEq (V t)] {c : Cuts A V} {P : I → Sq A}
  {a : Bundle A} {i : Bundle I} {d : Bundle D} {b : Bundle B} {k : Subfield ℂ}
  [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]

def tagged (c : Cuts A V) (T : D → Blocks V) (p : I × D) : Sq A :=
  insertBlock c p.1 (T p.2 p.1)

theorem CutBasis.raw (e : CutBasis P c)
    {F G : B → Sq A} (ht : Exposed k Γ i a P)
    (hi : Copies k Γ i) (hb : Copies k Γ b)
    (hf : Exposed k Γ b a F) (hg : Exposed k Γ b a G) :
    Exposed k Γ (i ⊙ₕ b ⊙ₕ b) a (tagged c (c.pairs F G)) := by
  have p := ht.lift_left (hb.product hb)
  have f := (hf.lift_left hb).lift_right hi
  have g := (hg.lift_right hb).lift_right hi
  have hu := hi.product (hb.product hb)
  have h := ((p.mul f hu).mul p hu).mul ((p.mul g hu).mul p hu) hu
  have he : tagged c (c.pairs F G) =
      fun z => P z.1 * F z.2.1 * P z.1 * (P z.1 * G z.2.2 * P z.1) :=
    funext fun z => e.reversed_product F G z.1 z.2
  rw [he]
  exact h

omit [Fintype I] [DecidableEq I] [Fintype A] [∀ t, DecidableEq (V t)] in
theorem CutBasis.denominator {T : B × B → Blocks V}
    (hb : Copies k Γ b) (h : Exposed k Γ (i ⊙ₕ b ⊙ₕ b) a (tagged c T)) :
    Exposed k Γ i a (fun t => insertBlock c t (selectedSum same T t)) := by
  have u := Draw.perm (.assoc _ _ _) h.swap_labels
  apply Draw.without_change (Draw.applyLeft (a := b ⊙ₕ b) (hb.alphabet.two false false) u)
  rintro ⟨t,r,s⟩
  change (∑ z : B × B, delta z.1 z.2 * (tagged c T (t,z)) r s) = _
  simp [Fintype.sum_prod_type,delta,tagged,selectedSum,map_sum,Matrix.sum_apply,same]

variable [DecidableEq A]

theorem CutBasis.normalized (e : CutBasis P c) {T : B × B → Blocks V}
    (ht : Exposed k Γ i a P) (hi : Copies k Γ i) (hb : Copies k Γ b)
    (h : Exposed k Γ (i ⊙ₕ b ⊙ₕ b) a (tagged c T)) (hu : FullSum same T) :
    ∃ Δ, Extends k Γ Δ ∧
      Exposed k Δ (i ⊙ₕ b ⊙ₕ b) a (tagged c (Residual.normalize same T)) := by
  let M (t : I) := selectedSum same T t
  let W (t : I) := insertBlock c t (M t)
  have l (t) : P t * W t = W t := by
    unfold W
    rw [← e.unit t,e.mul,Matrix.one_mul]
  have r (t) : W t * P t = W t := by
    unfold W
    rw [← e.unit t,e.mul,Matrix.mul_one]
  have p (t) : IsIdempotentElem (P t) := by
    rw [← e.unit t]
    exact (e.mul t 1 1).trans (by rw [Matrix.one_mul])
  have hw : Exposed k Γ i a W := CutBasis.denominator hb h
  obtain ⟨Δ,f,hv⟩ := hw.support_inverse ht hi p l r (fun t => (e.inverse (hu t)).1)
  have g := hv.lift_left ((hb.product hb).keep f)
  have hs := (h.keep f).mul g ((hi.product (hb.product hb)).keep f)
  refine ⟨Δ,f,?_⟩
  have he : tagged c (Residual.normalize same T) =
      fun z => tagged c T z * ((1 - P z.1 + W z.1)⁻¹ * P z.1) := by
    funext z
    obtain ⟨t,l⟩ := z
    simp only [tagged,Residual.normalize,W,M,(e.inverse (hu t)).2,e.mul]
  rw [he]
  exact hs

end Holant.Tower
