import Holant.StrandCoordinates

/-! # A missing direction on a strand gives a missing direction on its group -/

open Matrix
noncomputable section
namespace Holant.Layout.Strand
open Classical Replica Residual

variable {I : Type} {J : I → Type} {U V : ∀ i, J i → Type}

variable {D : I → Type} [DecidableEq I]

theorem axis_detect [∀ i, Nonempty (D i)] (i : I) {M : Sq (D i)}
    (h : axis i M = 0) : M = 0 := by
  let x : ∀ i, D i := fun i => Classical.arbitrary _
  ext a b
  have g := congrArg (fun A => A (Function.update x i a) (Function.update x i b)) h
  simpa only [Residual.axis,of_apply,Function.update_self,Function.update_idem,ite_eq_left,
    Matrix.zero_apply] using g

variable [Fintype I]

theorem kill_iff [∀ i, Fintype (D i)] (i : I) (M : Sq (D i)) (v : (∀ i, D i) → ℂ) :
    M * rowAt v i = 0 ↔ axis i M *ᵥ v = 0 := by
  have e (a z) : (axis i M *ᵥ v) (putSite i a z) = (M * rowAt v i) a z := by
    rw [axis_action,Matrix.mul_apply,show putSite i a z i = a by simp [putSite]]
    simp only [putSite_update,rowAt,of_apply]
  constructor
  · intro h
    funext x
    have g := e (x i) (fun j => x j.val)
    rw [putSite_all,h] at g
    exact g
  intro h
  ext a z
  rw [← e,h]
  rfl

variable [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] [∀ i j, Fintype (V i j)]

theorem group_kill (i : I) (j : J i) (M : Sq (V i j)) (v : (∀ z, flat V z) → ℂ)
    (h : M * rowAt v ⟨i,j⟩ = 0) :
    axis j M * rowAt (v ∘ (collect V).symm) i = 0 := by
  apply (kill_iff (D := block V) i (Residual.axis j M) _).mpr
  rw [group_axis (V := V) i j,(kill_iff (D := flat V) ⟨i,j⟩ M v).mp h]
  rfl

end Holant.Layout.Strand
