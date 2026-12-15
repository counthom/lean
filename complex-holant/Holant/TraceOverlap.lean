import Holant.TraceFiniteOrbit

/-! # The row and column of an overlap -/

open Matrix
open scoped Pointwise
noncomputable section
namespace Holant.Visibility
open Classical Module
variable {A : Type} [Fintype A] [DecidableEq A] {C : Context A} {e s t m n : Sq A}
  {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Action C V}

namespace Focus
variable {F : Focus ρ} {g : F.group} {U T : Submodule ℂ V}

def row (F : Focus ρ) (s : Sq A) : V →ₗ[ℂ] F.space := F.p.comp (ρ.act s)
def col (F : Focus ρ) (t : Sq A) : F.space →ₗ[ℂ] V := (ρ.act t).comp F.space.subtype

structure Contact (F : Focus ρ) (s t : Sq A) (g : F.group) : Prop where
  left : s ∈ C.S
  right : t ∈ C.S
  lift : F.Lift g.val (F.e*s*t*F.e)
  overlap : ∀ w, F.row s (F.col t w) = g.val w

theorem overlap (F : Focus ρ) (a : s ∈ C.S) (b : t ∈ C.S) :
    (∀ x, F.row s (F.col t x) = 0) ∨ ∃ g, F.Contact s t g := by
  have eq (x : F.space) : F.row s (F.col t x) = F.p (ρ.act (s*t) x.val) := by
    rw [Action.apply_mul a b]; rfl
  rcases F.alternative (C.mul a b) with z|⟨g,l,h⟩
  · exact Or.inl fun x => (eq x).trans (z x)
  rw [← mul_assoc F.e s t] at l
  exact Or.inr ⟨g,a,b,l,fun x => (eq x).trans (h x)⟩

theorem separate (F : Focus ρ) (h : ρ.irreducible) {x y : V}
    (l : ∀ s ∈ C.S, F.row s x = F.row s y) : x = y := by
  by_contra n
  obtain ⟨s,a,b⟩ := h.hit (sub_ne_zero.mpr n) F.nz
  have e := congrArg Subtype.val (l _ a)
  exact b (by rw [map_sub,map_sub,sub_eq_zero]; exact e)

theorem span_columns (F : Focus ρ) (h : ρ.irreducible)
    (l : ∀ t ∈ C.S, ∀ w, F.col t w ∈ T) : T = ⊤ := by
  let := F.nontrivial
  obtain ⟨x,n⟩ := exists_ne (0 : F.space)
  exact h.total (show x.val ≠ 0 from fun z => n (Subtype.ext z)) (fun _ m => l _ m x)

theorem find_column (F : Focus ρ) (h : ρ.irreducible) (a : s ∈ C.S) (n : F.row s ≠ 0) :
    ∃ t, ∃ g, F.Contact s t g := by
  by_contra r
  apply n
  apply LinearMap.ker_eq_top.mp
  apply F.span_columns h
  intro t b x
  exact ((F.overlap a b).resolve_right (fun k => r ⟨t,k⟩)) x

theorem find_row (F : Focus ρ) (h : ρ.irreducible) (b : t ∈ C.S) (n : F.col t ≠ 0) :
    ∃ s, ∃ g, F.Contact s t g := by
  by_contra r
  apply n
  apply LinearMap.ext
  intro x
  change F.col t x = 0
  apply F.separate h
  intro s a
  exact (((F.overlap a b).resolve_right (fun k => r ⟨s,k⟩)) x).trans (map_zero _).symm

end Focus
end Holant.Visibility
