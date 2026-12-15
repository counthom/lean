import Holant.TraceFixing

/-! # Restriction and quotient through complementary projections -/

open Matrix
open scoped Pointwise
noncomputable section
namespace Holant.Visibility
open Classical Module
variable {A : Type} [Fintype A] [DecidableEq A] {C : Context A} {e s t m n : Sq A}
  {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Action C V} {U T : Submodule ℂ V}

namespace Action

def stable (ρ : Action C V) (U : Submodule ℂ V) :=
  ∀ s ∈ Submodule.span ℂ C.S, ∀ x ∈ U, ρ.act s x ∈ U

theorem project_act (p : IsCompl T U) (l : ρ.stable U)
    (a : s ∈ Submodule.span ℂ C.S) (v : V) :
    T.projectionOnto U p (ρ.act s v) =
      T.projectionOnto U p (ρ.act s (T.projection U p v)) := by
  rw [← sub_eq_zero,← map_sub,← map_sub]
  exact Submodule.projectionOnto_apply_of_mem_right p (l _ a _ (Submodule.sub_projection_mem p v))

def part (ρ : Action C V) (p : IsCompl T U) (h : ρ.stable T ∨ ρ.stable U) :
    Action C T where
  act :=
    { toFun := fun a => (T.projectionOnto U p).comp ((ρ.act a).comp T.subtype)
      map_add' := fun a b => by
        ext1 x
        simp only [map_add,LinearMap.comp_apply,LinearMap.add_apply]
      map_smul' := fun c a => by
        ext1 x
        simp only [map_smul,LinearMap.comp_apply,LinearMap.smul_apply,RingHom.id_apply] }
  one := fun x => by
    change T.projectionOnto U p (ρ.act 1 x.val) = x
    rw [ρ.one,Submodule.projectionOnto_apply_left]
  mul := by
    intro a b m n x
    change T.projectionOnto U p (ρ.act (a*b) x.val) =
      T.projectionOnto U p (ρ.act a (T.projection U p (ρ.act b x.val)))
    rw [ρ.mul m n]
    rcases h with l|l
    · rw [Submodule.projection_apply_of_mem_left _ (l _ n x x.property)]
    exact project_act p l m _

theorem combine (p : IsCompl T U) (h : ρ.stable U)
    (i : (ρ.part p.symm (.inl h)).attained)
    (j : (ρ.part p (.inr h)).attained) : ρ.attained := by
  obtain ⟨a,m,f⟩ := i
  obtain ⟨b,n,g⟩ := j
  have fix (x : V) (l : x ∈ U) : ρ.act a x = x := by
    have r := congrArg Subtype.val (f ⟨x,l⟩)
    change U.projection T p.symm (ρ.act a x) = x at r
    rwa [Submodule.projection_apply_of_mem_left _ (h _ (C.sub m) _ l)] at r
  refine ⟨_,C.B.add_mem n (C.B.sub_mem m (C.prod m n)),fun x => ?_⟩
  have w : x - ρ.act b x ∈ U := by
    rw [← Submodule.projectionOnto_apply_eq_zero_iff p,map_sub,
      project_act p h (C.sub n),sub_eq_zero]
    exact (g _).symm
  rw [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,
    ρ.mul (C.sub m) (C.sub n),← map_sub,fix _ w,add_sub_cancel]

end Action
end Holant.Visibility
