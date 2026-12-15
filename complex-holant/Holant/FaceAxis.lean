import Holant.FaceAction

/-! # A missing direction in signed edge coordinates -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Strand Frozen
variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {x y : Data R N} {t : Choice N} {c : Closed R N}
variable {d : Profile R} {z : TableAt t}


section
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {V : A → Type} {W : B → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (W i)]
    {i : A} {j : B}

theorem axis_congr (e : (∀ a, V a) ≃ (∀ b, W b)) (r : V i ≃ W j)
    (get : ∀ x, e x j = r (x i))
    (put : ∀ x u, e (Function.update x i u) = Function.update (e x) j (r u))
    (L : Sq (V i)) (v : (∀ b, W b) → ℂ) :
    Residual.axis i L *ᵥ (v ∘ e) =
      (Residual.axis j (L.submatrix r.symm r.symm) *ᵥ v) ∘ e := by
  funext x
  rw [axis_action,Function.comp_apply,axis_action,get]
  refine Fintype.sum_equiv r _ _ fun u => ?_
  rw [submatrix_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply,Function.comp_apply,put]

omit [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B]
    [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] in
theorem matrix_ne {C D : Type} (e : C ≃ D) (L : Sq C) (h : L ≠ 0) :
    L.submatrix e.symm e.symm ≠ 0 := by
  intro l
  apply h
  ext u v
  simpa only [submatrix_apply,Equiv.symm_apply_apply,Matrix.zero_apply] using
    congrArg (fun M => M (e u) (e v)) l

end

variable [DecidableEq E]

theorem axis_place (c : Closed R N) (h : Fits t d) (p : Incidence R N)
    (L : Sq (Space d (c.equiv p))) (v : Grid t → ℂ) :
    Residual.axis (c.equiv p) L *ᵥ (v ∘ place c h) =
      (Residual.axis p (L.submatrix (recast (R := R) (e := (address R N p).1) (h p)).symm
        (recast (R := R) (e := (address R N p).1) (h p)).symm) *ᵥ v) ∘ place c h := by
  apply axis_congr (place c h) (recast (R := R) (e := (address R N p).1) (h p)) (fun _ => rfl)
  intro x u
  funext q
  rw [placed]
  by_cases w : q = p
  · subst q; erw [Function.update_self,Function.update_self]; rfl
  erw [Function.update_of_ne (c.equiv.injective.ne w),Function.update_of_ne w,placed]

end Holant.Layout.Network.Faces
