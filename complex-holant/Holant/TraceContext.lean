import Holant.TraceProjector
import Holant.Encode
import Holant.ResidualPowers
import Holant.ResidualCharpoly

/-!
# Trace visibility in a nonunital algebra

The set of matrices can be infinite. Closing under scalars and polynomial
limits does not enlarge the target algebra needed to hold its visible part.
-/

open Matrix
open scoped Pointwise
noncomputable section
namespace Holant.Visibility
open Classical Module
variable {A : Type} [Fintype A] [DecidableEq A]
  {S : Set (Sq A)} {B : Submodule ℂ (Sq A)} {M N : Sq A}

structure Context (A : Type) [Fintype A] [DecidableEq A] where
  S : Set (Sq A)
  mul : ∀ {s t}, s ∈ S → t ∈ S → s*t ∈ S
  closed : Words.cone S ⊆ S
  one : (1 : Sq A) ∈ Submodule.span ℂ S
  B : Submodule ℂ (Sq A)
  sub : B ≤ Submodule.span ℂ S
  prod : ∀ {s t}, s ∈ B → t ∈ B → s*t ∈ B
  visible : ∀ {s}, s ∈ S → s.trace ≠ 0 → s ∈ B

omit [DecidableEq A] in
theorem matrix_linear (f : Sq A →ₗ[ℂ] ℂ) : PolyFn entries f := by
  let L : (A × A → ℂ) →ₗ[ℂ] Sq A :=
    { toFun := fun x => Matrix.of (fun i j => x (i,j))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact PolyFn.linear (v := entries) (fun i => PolyFn.var entries i) (f.comp L)

omit [DecidableEq A] in
theorem visible_cone (h : ∀ s ∈ S, s.trace ≠ 0 → s ∈ B)
    (m : M ∈ Words.cone S) (n : M.trace ≠ 0) : M ∈ B := by
  by_contra r
  obtain ⟨f,hf,hk⟩ := Submodule.exists_le_ker_of_notMem r
  have p := (matrix_linear (Matrix.traceLinearMap A ℂ ℂ)).mul (matrix_linear f)
  apply hf
  apply (mul_eq_zero.mp (show M.trace * f M = 0 from p.zero m ?_)).resolve_left n
  rintro _ ⟨z,s,hs,rfl⟩
  change (z • s).trace * f (z • s) = 0
  by_cases t : s.trace = 0
  · rw [trace_smul,t,smul_zero,zero_mul]
  exact mul_eq_zero_of_right _ (hk (B.smul_mem _ (h _ hs t)))

omit [DecidableEq A] in
theorem span_prod (h : ∀ s ∈ S, ∀ t ∈ S, s*t ∈ S) (m : M ∈ Submodule.span ℂ S)
    (n : N ∈ Submodule.span ℂ S) : M*N ∈ Submodule.span ℂ S := by
  have e : Submodule.span ℂ S * Submodule.span ℂ S ≤ Submodule.span ℂ S := by
    rw [Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_,u,_,v,rfl⟩
    exact h _ u _ v
  exact e (Submodule.mul_mem_mul m n)

def prepare (h : ∀ s ∈ S, ∀ t ∈ S, s*t ∈ S) (o : 1 ∈ Submodule.span ℂ S)
    (b : ∀ s ∈ B, ∀ t ∈ B, s*t ∈ B) (v : ∀ s ∈ S, s.trace ≠ 0 → s ∈ B) : Context A where
  S := Words.cone S
  mul := Words.cone_mul h
  closed := fun _ m => Words.cone_of m fun _ t => t
  one := Submodule.span_mono (fun _ m => Words.actual m : S ⊆ Words.cone S) o
  B := B ⊓ Submodule.span ℂ (Words.cone S)
  sub := inf_le_right
  prod := fun s t => ⟨b _ s.1 _ t.1,
    span_prod (fun _ x _ y => Words.cone_mul h x y) s.2 t.2⟩
  visible := fun s n => ⟨visible_cone v s n,Submodule.subset_span s⟩

end Holant.Visibility
