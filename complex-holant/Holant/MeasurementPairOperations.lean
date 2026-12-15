import Holant.MeasurementRounds
import Holant.MeasurementOne

/-!
# Exposure of paired letters and displayed inverses

The first label selects the current corner, and two independent old
labels determine a letter and its inverse. Unused labels produce zero.
Pinning only the corner is enough to pass to an image frame and leave
the other two labels free.
-/

namespace Holant.Measurement
open Matrix
open scoped Kronecker
noncomputable section

variable {I J D B : Type} {k : Subfield ℂ} {Γ : Menu}
variable {a : Bundle I} {c : Bundle J} {b : Bundle D} {u : Bundle B}

namespace Exposed

theorem swap_labels {M : I × J → Sq D} (h : Exposed k Γ (a ⊙ₕ c) b M) :
    Exposed k Γ (c ⊙ₕ a) b (fun x => M x.swap) :=
  Draw.perm (.prod (.comm _ _) (.refl _)) h

theorem tensor [Fintype I] [DecidableEq I] {M : I → Sq D} {N : I → Sq B}
    (h : Exposed k Γ a b M) (g : Exposed k Γ a u N) (hc : Copies k Γ a) :
    Exposed k Γ a (b ⊙ₕ u) (fun i => M i ⊗ₖ N i) := by
  let e := (Bundle.Perm.assoc b b.dual (u ⊙ₕ u.dual)).trans
    ((Bundle.Perm.prod (.refl b) (((Bundle.Perm.assoc b.dual u u.dual).symm.trans
      (.prod (.comm b.dual u) (.refl u.dual))).trans (.assoc u b.dual u.dual))).trans
      (.symm (.assoc b u (b.dual ⊙ₕ u.dual))))
  have he := Draw.interchange (Draw.pair h g)
  have he' : Exposed k Γ (a ⊙ₕ a) (b ⊙ₕ u) (fun x => M x.1 ⊗ₖ N x.2) :=
    Draw.perm (.prod (.refl _) e) he
  exact he'.tied hc

theorem pin_first [Fintype I] [DecidableEq I] {M : I × J → Sq D}
    (h : Exposed k Γ (a ⊙ₕ c) b M) (hc : Copies k Γ a) (i : I) :
    Exposed k Γ c b (fun j => M (i,j)) := by
  have he := Draw.perm (.assoc _ _ _) h
  apply Draw.without_change (Draw.applyLeft (a := a) (hc.pin false i) he)
  intro z
  simp [pinFn]

theorem coordinates {A : Type} {t : Bundle I} {w : Bundle A} [Fintype D] {M : I → Sq D}
    {L : Matrix A D ℂ} {R : Matrix D A ℂ} (h : Exposed k Γ t b M)
    (hl : HasMap k Γ w b L) (hr : HasMap k Γ b w R) :
    Exposed k Γ t w (fun i => L * M i * R) := by
  have hh := Draw.join (i := b) (Draw.perm (.symm (.assoc _ _ _)) h) hr
  have hp := Draw.perm ((Bundle.Perm.prod (.comm _ _) (.refl _)).trans (.assoc _ _ _)) hh
  have hs := Draw.join (i := b) hl hp
  let e := ((Bundle.Perm.assoc w t w.dual).symm.trans
    (.prod (.comm w t) (.refl w.dual))).trans (.assoc t w w.dual)
  apply Draw.without_change (Draw.perm e hs)
  rintro ⟨i,r,s⟩
  exact congrArg (fun T => T r s) (Matrix.mul_assoc L (M i) R).symm

theorem compress [Fintype D] {M : I → Sq D} {E : Matrix D B ℂ} (h : Exposed k Γ a b M)
    (he : HasMap k Γ b u E) (he' : HasMap k Γ u b Eᴴ) :
    Exposed k Γ a u (fun i => restrictGate E (M i)) := h.coordinates he' he

end Exposed

variable [Fintype D]

def pairEntry (P : Sq D) (M : J → Sq D) (t : J × J) : Sq D :=
  readInverse P (M t.1) * M t.2

def pairList (P : I → Sq D) (M : J → Sq D) (x : I × J × J) : Sq D :=
  pairEntry (P x.1) (restrictTo (P x.1) M) x.2

def pairExchange (P : I → Sq D) (M : J → Sq D) (x : I × J × J) : Sq (D × D) :=
  pairList P M x ⊗ₖ pairList P M (x.1, x.2.swap)

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {P : I → Sq D} {M : J → Sq D}

theorem Exposed.expose_pairs (h : Exposed k Γ c b M)
    (ha : Exposed k Γ c b (fun j => (M j)ᴴ)) (hp : Exposed k Γ a b P)
    (hc : Copies k Γ c) (hd : Copies k Γ a) (ho : ∀ i, Projection (P i)) :
    ∃ Δ, Extends k Γ Δ ∧ Exposed k Δ (a ⊙ₕ c ⊙ₕ c) b (pairList P M) ∧
      Exposed k Δ (a ⊙ₕ c ⊙ₕ c) (b ⊙ₕ b) (pairExchange P M) := by
  obtain ⟨hm, hm'⟩ := h.restrict_both ha hp hc hd ho
  have hcop := hd.product hc
  have htr := (hm'.mul hm hcop).trace
  obtain ⟨Δ, e, hi⟩ := hcop.reweight htr invMonoidWithZeroHom (fun _ hz => k.inv_mem hz)
  let R (x : I × J) := readInverse (P x.1) (restricted P M x)
  have hr : Exposed k Δ (a ⊙ₕ c) b R := by
    have hh := ((hm'.keep e).weight (hcop.keep e) hi).weight (hcop.keep e)
      (hp.lift_left hc |>.keep e |>.trace)
    have he : R = fun x : I × J => (P x.1).trace •
        (((restricted P M x)ᴴ * restricted P M x).trace⁻¹ • (restricted P M x)ᴴ) := by
      funext x
      dsimp only [R]
      rw [readInverse, div_eq_mul_inv, mul_smul]
    rw [he]
    exact hh
  have hleft : Exposed k Δ (a ⊙ₕ c ⊙ₕ c) b (fun x => R (x.1,x.2.1)) :=
    Draw.perm (.prod (.assoc _ _ _) (.refl _)) (hr.lift_left (hc.keep e))
  have hright : Exposed k Δ (a ⊙ₕ c ⊙ₕ c) b
      (fun x => restricted P M (x.1, x.2.2)) :=
    Draw.perm (.prod ((Bundle.Perm.assoc _ _ _).trans (.prod (.refl _) (.comm _ _)))
      (.refl _)) ((hm.keep e).lift_left (hc.keep e))
  have hcop' := (hd.product (hc.product hc)).keep e
  have ht : Exposed k Δ (a ⊙ₕ c ⊙ₕ c) b (pairList P M) := hleft.mul hright hcop'
  have ht' : Exposed k Δ (a ⊙ₕ c ⊙ₕ c) b (fun x => pairList P M (x.1, x.2.swap)) :=
    Draw.perm (.prod (.prod (.refl _) (.comm _ _)) (.refl _)) ht
  exact ⟨Δ, e, ht, ht.tensor ht' hcop'⟩

end
end Holant.Measurement
