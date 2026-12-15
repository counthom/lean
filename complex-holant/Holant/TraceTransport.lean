import Holant.TraceOverlap

/-!
# Transport along nonzero overlaps

Let T be a subspace of U containing the image of U under the visible
algebra. An overlap identifies a column preimage with a row image and
carries the former into T. The row image is stable under visible lifts.
-/

open Matrix
open scoped Pointwise
noncomputable section
namespace Holant.Visibility
open Classical Module
variable {A : Type} [Fintype A] [DecidableEq A] {C : Context A} {e s t m n : Sq A}
  {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Action C V}

namespace Focus
variable {F : Focus ρ} {g : F.group} {U T : Submodule ℂ V}

structure Push (ρ : Action C V) (U T : Submodule ℂ V) : Prop where
  le : T ≤ U
  into : ∀ b ∈ C.B, ∀ v ∈ U, ρ.act b v ∈ T

theorem Contact.transfer (h : F.Contact s t g) (p : Push ρ U T) {x : V} (u : x ∈ U)
    (k : F.group) (a : F.Lift k.val m) (z : m.trace ≠ 0) :
    F.col t (g.val.symm (k.val (F.row s x))) ∈ T := by
  obtain ⟨n,l,_,r⟩ := h.lift.inverse
  have b := C.visible (C.mul (C.mul (C.mul h.right l.mem) a.mem) h.left)
    (ne_of_eq_of_ne (a.toCorner.insert_trace l.toCorner r) z)
  have f := p.into _ b _ u
  change ρ.act t ((g.val⁻¹ (k.val (F.row s x))).val) ∈ T
  rw [l.act,a.act]
  change ρ.act t (ρ.act n (ρ.act m (ρ.act F.e (ρ.act s x)))) ∈ T
  rw [← Action.apply_mul a.mem F.mem,a.right]
  rw [Action.apply_mul (C.mul (C.mul h.right l.mem) a.mem) h.left,
    Action.apply_mul (C.mul h.right l.mem) a.mem,Action.apply_mul h.right l.mem] at f
  exact f

theorem Contact.back (h : F.Contact s t g) (p : Push ρ U T) {x : V} (u : x ∈ U) :
    F.col t (g.val.symm (F.row s x)) ∈ T :=
  h.transfer p u 1 (m := F.e) ⟨F.corner,fun y => (F.fixed y).symm⟩ F.trace

theorem Contact.into (h : F.Contact s t g) (p : Push ρ U T)
    {w : F.space} (l : F.col t w ∈ U) : F.col t w ∈ T := by
  have y := h.back p l
  rwa [h.overlap,g.val.symm_apply_apply] at y

theorem Contact.identify (h : F.Contact s t g) (p : Push ρ U T) :
    U.map (F.row s) = move g (U.comap (F.col t)) := by
  apply le_antisymm
  · rintro _ ⟨x,u,rfl⟩
    exact ⟨_,p.le (h.back p u),g.val.apply_symm_apply _⟩
  rintro _ ⟨w,l,rfl⟩
  exact ⟨F.col t w,l,h.overlap w⟩

theorem Contact.finite [FiniteDimensional ℂ V] (h : F.Contact s t g) (p : Push ρ U T) :
    (orbit F.group (U.map (F.row s))).Finite := by
  apply orbit_finite
  rintro k m a z _ ⟨x,u,rfl⟩
  refine ⟨_,p.le (h.transfer p u k a z),?_⟩
  rw [h.overlap,g.val.apply_symm_apply]

end Focus
end Holant.Visibility
