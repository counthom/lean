import Holant.TraceCorner

/-!
# Simple representations of the span of the returns

Only the representation on the span is relevant. We keep a linear map
on the entire matrix space so restriction and quotient use projections.
-/

open Matrix
open scoped Pointwise
noncomputable section
namespace Holant.Visibility
open Classical Module
variable {A : Type} [Fintype A] [DecidableEq A] {C : Context A} {e s t m n : Sq A}
  {V : Type} [AddCommGroup V] [Module ℂ V]

structure Action (C : Context A) (V : Type) [AddCommGroup V] [Module ℂ V] where
  act : Sq A →ₗ[ℂ] Module.End ℂ V
  one : ∀ v, act 1 v = v
  mul : ∀ {s t}, s ∈ Submodule.span ℂ C.S → t ∈ Submodule.span ℂ C.S →
    ∀ v, act (s*t) v = act s (act t v)

namespace Action
variable {ρ : Action C V}

theorem apply_mul (h : s ∈ C.S) (g : t ∈ C.S) (v : V) :
    ρ.act (s*t) v = ρ.act s (ρ.act t v) :=
  ρ.mul (Submodule.subset_span h) (Submodule.subset_span g) _

def irreducible (ρ : Action C V) : Prop :=
  ∀ U : Submodule ℂ V, (∀ a ∈ C.S, ∀ x ∈ U, ρ.act a x ∈ U) → U = ⊥ ∨ U = ⊤

def atVec (ρ : Action C V) (x : V) : Sq A →ₗ[ℂ] V :=
  { toFun := fun a => ρ.act a x
    map_add' := fun a b => by rw [map_add]; rfl
    map_smul' := fun a b => by rw [map_smul]; rfl }

theorem on_span {x : V} {U : Submodule ℂ V}
    (l : ∀ a ∈ C.S, ρ.act a x ∈ U) (h : s ∈ Submodule.span ℂ C.S) :
    ρ.act s x ∈ U :=
  show s ∈ U.comap (ρ.atVec x) from Submodule.span_le.mpr (fun _ m => l _ m) h

theorem irreducible.total (h : ρ.irreducible) {x : V} (hx : x ≠ 0)
    {U : Submodule ℂ V} (l : ∀ a ∈ C.S, ρ.act a x ∈ U) : U = ⊤ := by
  let T := (Submodule.span ℂ C.S).map (ρ.atVec x)
  have f : T ≤ U := by
    rintro _ ⟨a,m,rfl⟩
    exact on_span l m
  have n : T ≠ ⊥ := by
    have e : x ∈ T := ⟨1,C.one,ρ.one _⟩
    exact fun r => hx (Submodule.mem_bot ℂ |>.mp (r ▸ e))
  have g : T = ⊤ := (h T (by
    rintro a ha _ ⟨b,hb,rfl⟩
    have m := Submodule.subset_span (R := ℂ) ha
    exact ⟨a*b,span_prod (fun _ p _ q => C.mul p q) m hb,ρ.mul m hb _⟩)).resolve_left n
  exact top_unique (g ▸ f)

theorem irreducible.hit (h : ρ.irreducible) {x : V} (hx : x ≠ 0)
    {W : Type} [AddCommGroup W] [Module ℂ W] {f : V →ₗ[ℂ] W} (n : f ≠ 0) :
    ∃ a ∈ C.S, f (ρ.act a x) ≠ 0 := by
  by_contra! r
  exact n (LinearMap.ker_eq_top.mp (h.total hx (U := LinearMap.ker f) r))

theorem test {W : Type} [AddCommGroup W] [Module ℂ W] {f : V →ₗ[ℂ] W} (n : f ≠ 0) :
    ∃ x, f x ≠ 0 := by
  by_contra! r
  exact n (LinearMap.ext r)

end Action

end Holant.Visibility
