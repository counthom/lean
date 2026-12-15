import Holant.TraceFocus

/-! # The group acting on the image of the chosen idempotent -/

open Matrix
open scoped Pointwise
noncomputable section
namespace Holant.Visibility
open Classical Module
variable {A : Type} [Fintype A] [DecidableEq A] {C : Context A} {e s t m n : Sq A}
  {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Action C V}

namespace Focus
variable {F : Focus ρ}

structure Lift (F : Focus ρ) (g : F.space ≃ₗ[ℂ] F.space) (m : Sq A) : Prop
    extends Corner C F.e m where
  act : ∀ x : F.space, (g x).val = ρ.act m x.val

variable {g k : F.space ≃ₗ[ℂ] F.space}

theorem Lift.mul (h : F.Lift g m) (l : F.Lift k n) : F.Lift (g*k) (m*n) :=
  ⟨h.toCorner.mul l.toCorner,fun x => by
    change (g (k x)).val = _
    rw [h.act,l.act,Action.apply_mul h.mem l.mem]⟩

theorem Lift.ne (h : F.Lift g m) : ρ.act m ≠ 0 := by
  let := F.nontrivial
  obtain ⟨x,hx⟩ := exists_ne (0 : F.space)
  intro z
  apply hx
  apply g.injective
  apply Subtype.ext
  rw [h.act,z,map_zero]
  rfl

theorem Lift.inverse (h : F.Lift g m) :
    ∃ n, F.Lift g⁻¹ n ∧ n*m = F.e ∧ m*n = F.e := by
  obtain ⟨n,l,u,v⟩ := h.toCorner.inverse F.idem (F.least _ h.mem h.ne)
  refine ⟨n,⟨l,?_⟩,u,v⟩
  intro x
  obtain ⟨x,rfl⟩ := g.surjective x
  change (g.symm (g x)).val = _
  rw [g.symm_apply_apply,h.act,← Action.apply_mul l.mem h.mem,u,F.fixed]

def group (F : Focus ρ) : Subgroup (F.space ≃ₗ[ℂ] F.space) where
  carrier := {g | ∃ m, F.Lift g m}
  one_mem' := ⟨F.e,F.corner,fun x => (F.fixed x).symm⟩
  mul_mem' := by
    rintro g k ⟨m,h⟩ ⟨n,l⟩
    exact ⟨_,h.mul l⟩
  inv_mem' := by
    rintro g ⟨m,h⟩
    obtain ⟨n,l,_⟩ := h.inverse
    exact ⟨n,l⟩

def shrink (F : Focus ρ) (m : Sq A) : F.space →ₗ[ℂ] F.space :=
  F.p.comp ((ρ.act m).comp F.space.subtype)

theorem shrink_val (h : Corner C F.e m) (x : F.space) :
    (F.shrink m x).val = ρ.act m x.val := by
  change ρ.act F.e (ρ.act m x.val) = _
  rw [← Action.apply_mul F.mem h.mem,h.left]

theorem shrink_pair (h : Corner C F.e m) (l : Corner C F.e n)
    (b : m*n = F.e) (x : F.space) : F.shrink m (F.shrink n x) = x := by
  apply Subtype.ext
  rw [shrink_val h,shrink_val l,← Action.apply_mul h.mem l.mem,b,F.fixed]

theorem lifts (h : Corner C F.e m) (z : ρ.act m ≠ 0) : ∃ g : F.group, F.Lift g.val m := by
  obtain ⟨n,l,u,v⟩ := h.inverse F.idem (F.least _ h.mem z)
  let a : F.space ≃ₗ[ℂ] F.space :=
    { toLinearMap := F.shrink m
      invFun := F.shrink n
      left_inv := shrink_pair l h u
      right_inv := shrink_pair h l v }
  have r : F.Lift a m := ⟨h,shrink_val h⟩
  exact ⟨⟨a,m,r⟩,r⟩

end Focus
end Holant.Visibility
