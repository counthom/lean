import Holant.PathJoin

/-!
# Changing the open endpoint

The column of a chosen new slot is the only axis that stays separate.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Layout.Path
open Classical Replica Residual

variable {I P A Z : Type} [DecidableEq I] {U W : I → Type}
  {w : ∀ i, Bundle (W i)} {a : Bundle A} {z : Bundle Z} {k : Subfield ℂ} {Γ : Menu}

def turn (f : Matrix P (∀ i, U i) ℂ) (i : I) : Matrix (P × (∀ j, Others U i j)) (U i) ℂ :=
  of fun x b => f x.1 (putSite i b x.2)

variable [Fintype I]

def tail (w : ∀ i, Bundle (W i)) (i : I) := Packing.choose (fun l : Neighbour i => w l.val)

def exitAt (w : ∀ i, Bundle (W i)) (i : I) (M : Matrix A (∀ i, W i) ℂ) :=
  (turn M i).submatrix (Prod.map id (tail w i).place.symm) id

theorem exit_cone {f : Z → Matrix A (∀ i, W i) ℂ} (h : Rows k Γ z a w f) (i : I) :
    Slices k Γ z ((a ⊙ₕ (tail w i).slots) ⊙ₕ w i)
      (fun t x => exitAt w i (f t) x.1 x.2) := by
  obtain ⟨p,hp⟩ := h
  let q := tail w i
  let u (x : ∀ i, W i) := (x i,q.place (fun j => x j.val))
  have g : marks p.slots p.place = marks (w i ⊙ₕ q.slots) u := by
    refine (p.law id).trans ?_
    rw [sum_others _ i,marks]
    exact congrArg (_ + ·) (q.law (fun (x : ∀ i, W i) j => x j.val)).symm
  obtain ⟨e,he,hu⟩ := match_marks g
  apply (hp.perm (((Bundle.Perm.refl a).prod (he.trans (.comm _ _))).trans
    (.symm (.assoc _ _ _)))).same
  rintro t ⟨⟨b,v⟩,s⟩
  obtain ⟨x,hx⟩ := (p.place.trans e).surjective (s,v)
  change e (p.place x) = (s,v) at hx
  change f t b (p.place.symm (e.symm (s,v))) = f t b (putSite i s (q.place.symm v))
  rw [← hx,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rw [Prod.mk.inj (hx.symm.trans (hu x)) |>.1,Prod.mk.inj (hx.symm.trans (hu x)) |>.2]
  simp only [Equiv.symm_apply_apply,putSite_all]

variable [Fintype P] [∀ i, Fintype (U i)]

theorem turn_frame (E : Matrix A P ℂ) (L : ∀ i, Matrix (W i) (U i) ℂ)
    (M : Matrix P (∀ i, U i) ℂ) (i : I) :
    turn (E * M * (across L)ᵀ) i = (E ⊗ₖ exceptAt L i) * turn M i * (L i)ᵀ := by
  ext ⟨a,x⟩ b
  change (E*M*(across L)ᵀ) a (atSite W i (b,x)) = _
  rw [mul_apply,← (atSite U i).sum_comp,Fintype.sum_prod_type]
  simp only [mul_apply,Finset.sum_mul,Fintype.sum_prod_type,transpose_apply,kroneckerMap_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun y _ => ?_
  rw [atSite_entry L i]
  change E a d * M d (atSite U i (c,y)) *
    (L i ((atSite W i).symm (atSite W i (b,x))).1 ((atSite U i).symm (atSite U i (c,y))).1 *
      exceptAt L i ((atSite W i).symm (atSite W i (b,x))).2
      ((atSite U i).symm (atSite U i (c,y))).2) =
    E a d * exceptAt L i x y * M d (atSite U i (c,y)) * L i b c
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  ring

def restFrame (w : ∀ i, Bundle (W i)) (i : I) (L : ∀ i, Matrix (W i) (U i) ℂ) :=
  (exceptAt L i).submatrix (tail w i).place.symm id

omit [Fintype P] [∀ i, Fintype (U i)] in
theorem rest_frame [∀ i, Fintype (W i)] (w : ∀ i, Bundle (W i)) (i : I)
    {L : ∀ i, Matrix (W i) (U i) ℂ} (h : ∀ i, Frame (L i)) : Frame (restFrame w i L) := by
  rw [frame_iff,restFrame,conjTranspose_submatrix,submatrix_mul_equiv,submatrix_id_id]
  exact (across_frame (fun j : Neighbour i => h j.val)).eq

theorem exit_frame (w : ∀ i, Bundle (W i)) (i : I) (E : Matrix A P ℂ)
    (L : ∀ i, Matrix (W i) (U i) ℂ) (M : Matrix P (∀ i, U i) ℂ) :
    exitAt w i (E * M * (across L)ᵀ) =
      (E ⊗ₖ restFrame w i L) * turn M i * (L i)ᵀ := by
  rw [exitAt,turn_frame]
  rfl

end Holant.Layout.Path
