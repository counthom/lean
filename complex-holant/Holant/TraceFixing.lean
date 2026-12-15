import Holant.TraceRecovery

/-! # From fixing a single vector to fixing a basis -/

open Matrix
open scoped Pointwise
noncomputable section
namespace Holant.Visibility
open Classical Module
variable {A : Type} [Fintype A] [DecidableEq A] {C : Context A} {e s t m n : Sq A}
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {ρ : Action C V}

namespace Action

theorem irreducible.point [Nontrivial V] (h : ρ.irreducible) (x : V) :
    ∃ b ∈ C.B, ρ.act b x = x := by
  obtain ⟨F⟩ := h.focus
  let T := C.B.map (ρ.atVec x)
  let U := ⨅ b : C.B, T.comap (ρ.act b)
  have f : Focus.Push ρ U T := by
    constructor
    · rintro _ ⟨a,m,rfl⟩
      apply (Submodule.mem_iInf _).mpr
      intro b
      exact ⟨_,C.prod b.property m,ρ.mul (C.sub b.property) (C.sub m) _⟩
    exact fun b k _ l => (Submodule.mem_iInf _).mp l ⟨b,k⟩
  have a : x ∈ U := (Submodule.mem_iInf _).mpr (fun b => ⟨_,b.property,rfl⟩)
  rw [f.eq F h] at a
  exact a

omit [FiniteDimensional ℂ V] in
theorem finite_fix (f : ∀ x, ∃ b ∈ C.B, ρ.act b x = x)
    {I : Type} (x : I → V) (l : Finset I) : ∃ b ∈ C.B, ∀ i ∈ l, ρ.act b (x i) = x i := by
  induction l using Finset.induction_on with
  | empty => exact ⟨0,C.B.zero_mem,by simp⟩
  | @insert i l _ ih =>
    obtain ⟨b,k,g⟩ := ih
    obtain ⟨a,m,r⟩ := f (x i - ρ.act b (x i))
    refine ⟨_,C.B.add_mem k (C.B.sub_mem m (C.prod m k)),?_⟩
    intro j hj
    rw [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,
      ρ.mul (C.sub m) (C.sub k),← map_sub]
    rcases Finset.mem_insert.mp hj with d|e
    · rw [d,r,add_sub_cancel]
    rw [g j e,sub_self,map_zero,add_zero]

def attained (ρ : Action C V) := ∃ b ∈ C.B, ∀ v, ρ.act b v = v

theorem irreducible.attained [Nontrivial V] (h : ρ.irreducible) : ρ.attained := by
  let β := Module.finBasis ℂ V
  obtain ⟨b,k,g⟩ := finite_fix h.point β Finset.univ
  have e : ρ.act b = LinearMap.id := β.ext (fun i => g i (Finset.mem_univ _))
  exact ⟨b,k,fun v => LinearMap.congr_fun e v⟩

end Action
end Holant.Visibility
