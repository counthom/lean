import Holant.TraceUnit

/-!
# Realignment and its trace projection

The support of the realigned algebra is obtained on the full wire.
Testing a three-slot matrix against an arbitrary second one contracts
two slots and gives an element of the same realigned algebra.
-/

open Matrix Module
open scoped Kronecker
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement

variable {Γ Ω : Menu} {A B I : Type} {a : Bundle A} [Fintype A] [Fintype B] [Fintype I]
  {k : Subfield ℂ} {P : I → Sq A}
  {H : Submodule ℂ (Sq (A × A))} {L : Submodule ℂ (Sq (A × A × A))} {U : Super A A}

theorem spread_pair (X Y : Sq (A × B)) :
    (spread X * spread (reindex (Equiv.prodComm _ _) Y)).trace = (X*Y).trace := by
  let e : ((A × A) × B × B) ≃ ((A × B) × A × B) :=
    { toFun := fun z => ((z.1.1,z.2.2), (z.1.2,z.2.1))
      invFun := fun z => ((z.1.1,z.2.1), (z.2.2,z.1.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simp only [trace,diag_apply,mul_apply,← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun _ => rfl

def unpair : Sq (A × A) →ₗ[ℂ] Super A A where
  toFun := uncouple
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def realignSpace (H : Submodule ℂ (Sq (A × A))) := H.map unpair

omit [Fintype A] in
theorem Family.uncouple (h : Family k Γ (a ⊙ₕ a) H) :
    Family k Γ (ends a) (realignSpace H) := by
  obtain ⟨J,f,j,F,u,x,rfl⟩ := h
  refine ⟨J,f,j,_,u,x.uncouple,?_⟩
  rw [realignSpace,Submodule.map_span,← Set.range_comp]
  rfl

structure LegUnit (k : Subfield ℂ) (Γ : Menu) (a : Bundle A)
    (H : Submodule ℂ (Sq (A × A))) (U : Super A A) : Prop where
  support : Supported U (realignSpace H)
  available : Admits k Γ (ends a) (ends a) U

variable [DecidableEq A] {S : Subalgebra ℂ (Sq A)}

namespace ThreeLevels

variable (h : ThreeLevels k Ω Γ a S P H L)
include h

theorem unpaired_sound : Sound (realignSpace H) := by
  rintro _ ⟨X,hx,rfl⟩ e
  have he : X = 0 := by
    apply h.two.sound _ hx
    intro Y hy
    rw [← spread_pair]
    exact e _ ⟨_,h.reverse hy,rfl⟩
  rw [he,map_zero]

theorem unpaired_mul : Multiplicative (realignSpace H) := by
  rintro _ ⟨X,hx,rfl⟩ _ ⟨Y,hy,rfl⟩
  exact ⟨_,h.compose hx hy,rfl⟩

theorem leg_unit [IsAlgClosed k] [ConjField k] : ∃ U, LegUnit k Γ a H U := by
  obtain ⟨U,p,u⟩ := h.two.family.uncouple.unit h.one.over h.unpaired_sound h.unpaired_mul
  exact ⟨U,p,u⟩

end ThreeLevels

namespace LegUnit

variable (u : LegUnit k Γ a H U)
include u

omit [DecidableEq A] in
theorem cell : realigned U ∈ H := by
  obtain ⟨X,hx,e⟩ := u.support.mem
  rw [← e]
  exact hx

omit [DecidableEq A] in
theorem idem : U * U = U := u.support.idem

omit [DecidableEq A] in
theorem fix {X} (hx : X ∈ H) : U * spread X = spread X :=
  u.support.left _ ⟨_,hx,rfl⟩

omit [DecidableEq A] in
theorem leg {X} (hx : X ∈ H) (Y : Sq A) : act U (act (spread X) Y) = act (spread X) Y := by
  rw [← act_mul,u.fix hx]

theorem third (h : ThreeLevels k Ω Γ a S P H L) {X} (hx : X ∈ L) :
    U * spread X = spread X := by
  have he : splice (realigned U) X - X = 0 := by
    apply h.top.sound _ (L.sub_mem (h.first u.cell hx) hx)
    intro Y hy
    have hh := u.fix (h.pair hx hy)
    rw [spread_splice,← Matrix.mul_assoc] at hh
    rw [Matrix.sub_mul,trace_sub,← spread_pair,← spread_pair X,spread_splice]
    change (U * spread X * _).trace - _ = _
    rw [hh,sub_self]
  exact congrArg spread (sub_eq_zero.mp he)

theorem top_leg (h : ThreeLevels k Ω Γ a S P H L) {X} (hx : X ∈ L) (Y : Sq (A × A)) :
    act U (act (spread X) Y) = act (spread X) Y := by
  rw [← act_mul,u.third h hx]

end LegUnit
end Holant.Tower
