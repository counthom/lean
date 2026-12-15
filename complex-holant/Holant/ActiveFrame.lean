import Holant.CarryImages
import Holant.InputCharts

/-!
# An actual return on the support of an unlabelled slot

Only the adjoint belongs to a cone. The compressed determinant is a
polynomial in the opposite drawing, hence one drawing suffices.
-/

open Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Holant.Layout.Compression
open Classical Replica Residual

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    {M : Matrix A B ℂ} {F : Matrix A C ℂ}

structure ActiveFrame (M : Matrix A B ℂ) (F : Matrix A C ℂ) : Prop where
  frame : Frame F
  fixes : F * Fᴴ * M = M
  unit : IsUnit (Fᴴ * (M * Mᴴ) * F)

omit [DecidableEq B] in
theorem active_frame (h : M ≠ 0) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Nonempty I) (T : Matrix A I ℂ),
      ActiveFrame M T := by
  obtain ⟨P,hP,_⟩ := exists_stable_projector (M * Mᴴ)
  have hp := posSemidef_self_mul_conjTranspose M
  have g := hP.support hp.isHermitian
  have hm : P * M = M :=
    (gram_drop (g.fixes.trans (Matrix.one_mul _).symm)).trans (Matrix.one_mul _)
  have hn : P ≠ 0 := by intro e; exact h (hm.symm.trans (by rw [e,Matrix.zero_mul]))
  obtain ⟨I,fi,n,T,f,_,_,e⟩ := g.proj.nonempty_frame (k := ⊤) (fun _ _ => trivial) hn
  let d := Classical.typeDecidableEq I
  exact ⟨I,fi,d,n,T,f,by rwa [e],(g.faithful hp f e).isUnit⟩

omit [DecidableEq A] [DecidableEq B] in
theorem ActiveFrame.partner [Nonempty C] {a : Bundle A} {b : Bundle B} {Γ : Menu}
    (h : ActiveFrame M F) (s : StableCones ⊤ Γ) (u : HasMap ⊤ Γ a b M) :
    ∃ L, HasMap ⊤ Γ b a L ∧ IsUnit (Fᴴ * (M * L) * F) := by
  let T (v : B × A → ℂ) : Matrix B A ℂ := of fun i j => v (i,j)
  have t : PolyMatrix id T := fun i j => PolyFn.var id (i,j)
  have hp := PolyFn.det ((((PolyMatrix.const id Fᴴ).mul
    ((PolyMatrix.const id M).mul t))).mul (.const _ F))
  have g := (coneMap_of_has u).adjoint s
  by_contra hn
  apply ((isUnit_iff_isUnit_det _).mp h.unit).ne_zero
  apply hp.zero g
  rintro _ (rfl|⟨w,d,z,rfl⟩)
  · change (Fᴴ * (M * (0 : Matrix B A ℂ)) * F).det = 0
    simp
  by_contra he
  exact hn ⟨T (z • w),Draw.scale z (by trivial) d,
    (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr he)⟩

end Holant.Layout.Compression
