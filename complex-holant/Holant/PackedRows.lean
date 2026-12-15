import Holant.SlotPacking
import Holant.SlicesCone
import Holant.ResidualPartitions

/-!
# Reading a labelled tensor from any slot and any partition
-/

open Matrix
noncomputable section
namespace Holant.Layout
open Classical Replica Residual

variable {I A Z : Type} [Fintype I] [DecidableEq I] {W : I → Type}
  {w : ∀ i, Bundle (W i)} {a : Bundle A} {z : Bundle Z} {k : Subfield ℂ} {Γ : Menu}

def Joint (k : Subfield ℂ) (Γ : Menu) (z : Bundle Z) (w : ∀ i, Bundle (W i))
    (v : Z → (∀ i, W i) → ℂ) : Prop :=
  ∃ p : Packing w, Slices k Γ z p.slots (fun t x => v t (p.place.symm x))

def Rows (k : Subfield ℂ) (Γ : Menu) (z : Bundle Z) (a : Bundle A) (w : ∀ i, Bundle (W i))
    (f : Z → Matrix A (∀ i, W i) ℂ) : Prop :=
  ∃ p : Packing w, Slices k Γ z (a ⊙ₕ p.slots)
    (fun t x => f t x.1 (p.place.symm x.2))

theorem Joint.rows {v : Z → (∀ i, W i) → ℂ} (h : Joint k Γ z w v) (i : I) :
    Rows k Γ z (w i) (fun j : Neighbour i => w j.val) (fun t => rowAt (v t) i) := by
  obtain ⟨p,hp⟩ := h
  let q := Packing.choose (fun j : Neighbour i => w j.val)
  let f (x : ∀ i, W i) := (x i,q.place (fun j => x j.val))
  have g : marks p.slots p.place = marks (w i ⊙ₕ q.slots) f := by
    refine (p.law id).trans ?_
    rw [sum_others _ i,marks]
    exact congrArg (_ + ·) (q.law (fun (x : ∀ i, W i) j => x j.val)).symm
  obtain ⟨e,he,hu⟩ := match_marks g
  refine ⟨q,(hp.perm he).same ?_⟩
  intro t y
  obtain ⟨x,rfl⟩ := (p.place.trans e).surjective y
  rw [Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply,hu]
  simp only [f,rowAt,of_apply,Equiv.symm_apply_apply,putSite_all]

variable {f : Z → Matrix A (∀ i, W i) ℂ}

omit [DecidableEq I] in
theorem Rows.read (h : Rows k Γ z a w f) (p : Packing w) :
    Slices k Γ z (a ⊙ₕ p.slots) (fun t x => f t x.1 (p.place.symm x.2)) := by
  obtain ⟨q,hq⟩ := h
  apply (hq.perm (.prod (.refl a) (q.change p))).same
  intro t x
  simp

theorem Rows.split (h : Rows k Γ z a w f) {i : I} {s : Finset I} (hi : i ∉ s)
    (q : Packing (fun j : s => w j.val))
    (r : Packing (fun j : {j // j ∉ insert i s} => w j.val)) :
    Slices k Γ z ((a ⊙ₕ w i ⊙ₕ q.slots) ⊙ₕ r.slots)
      (fun t x => slotCut (f t) hi (x.1.1,x.1.2.1,q.place.symm x.1.2.2)
        (r.place.symm x.2)) := by
  obtain ⟨p,hp⟩ := h
  let u (x : ∀ i, W i) :=
    ((x i,q.place (fun j => x j.val)),r.place (fun j => x j.val))
  have g : marks p.slots p.place = marks ((w i ⊙ₕ q.slots) ⊙ₕ r.slots) u := by
    refine (p.law id).trans ?_
    rw [sum_split _ hi,marks,marks]
    exact congrArg₂ (· + ·)
      (congrArg (_ + ·) (q.law (fun (x : ∀ i, W i) j => x j.val)).symm)
      (r.law (fun (x : ∀ i, W i) j => x j.val)).symm
  obtain ⟨e,he,hu⟩ := match_marks g
  have v := hp.perm (((Bundle.Perm.refl a).prod he).trans (.symm (.assoc _ _ _)))
  apply v.same
  rintro t ⟨⟨j,l⟩,m⟩
  obtain ⟨x,hx⟩ := (p.place.trans e).surjective (l,m)
  change e (p.place x) = (l,m) at hx
  change f t j (p.place.symm (e.symm (l,m))) =
    f t j (coordinatesAt W hi ((l.1,q.place.symm l.2),r.place.symm m))
  rw [← hx,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  have hl := congrArg Prod.fst (hx.symm.trans (hu x))
  have hm := congrArg Prod.snd (hx.symm.trans (hu x))
  change l = _ at hl
  change m = _ at hm
  rw [hl,hm]
  simp only [u,Equiv.symm_apply_apply]
  exact congrArg (f t j) ((coordinatesAt W hi).apply_symm_apply x).symm

end Holant.Layout
