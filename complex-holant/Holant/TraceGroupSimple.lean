import Holant.TraceGroup

/-! # Irreducibility of the corner action -/

open Matrix
open scoped Pointwise
noncomputable section
namespace Holant.Visibility
open Classical Module
variable {A : Type} [Fintype A] [DecidableEq A] {C : Context A} {e s t m n : Sq A}
  {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Action C V}

namespace Focus
variable {F : Focus ρ}

theorem compressed (F : Focus ρ) (a : s ∈ C.S) (x : F.space) :
    (F.p (ρ.act s x.val)).val = ρ.act (F.e*s*F.e) x.val := by
  rw [Action.apply_mul (C.mul F.mem a) F.mem,F.fixed,Action.apply_mul F.mem a]
  rfl

theorem alternative (F : Focus ρ) (a : s ∈ C.S) :
    (∀ x : F.space, F.p (ρ.act s x.val) = 0) ∨
    ∃ g : F.group, F.Lift g.val (F.e*s*F.e) ∧
      ∀ x : F.space, F.p (ρ.act s x.val) = g.val x := by
  by_cases z : ρ.act (F.e*s*F.e) = 0
  · left
    intro x
    exact Subtype.ext (by rw [F.compressed a,z]; rfl)
  obtain ⟨g,l⟩ := lifts (F.compress a) z
  exact .inr ⟨g,l,fun x => Subtype.ext ((F.compressed a x).trans (l.act x).symm)⟩

theorem simple (F : Focus ρ) (h : ρ.irreducible) : Simple F.group := by
  intro U r
  by_cases u : U = ⊥
  · exact Or.inl u
  obtain ⟨x,hx,n⟩ : ∃ x ∈ U, x ≠ 0 := by
    by_contra! p
    exact u (bot_unique fun x a => (Submodule.mem_bot ℂ).mpr (p x a))
  have v : x.val ≠ 0 := fun l => n (Subtype.ext l)
  have f : U.comap F.p = ⊤ := by
    refine h.total v ?_
    intro a ha
    change F.p (ρ.act a x.val) ∈ U
    rcases F.alternative ha with z|⟨g,_,t⟩
    · rw [z]; exact U.zero_mem
    rw [t]
    exact r g (move_mem g hx)
  right
  apply top_unique
  intro y _
  have m : y.val ∈ U.comap F.p := by rw [f]; trivial
  change F.p y.val ∈ U at m
  rwa [F.retract] at m

end Focus
end Holant.Visibility
