import Holant.ResidualControl

/-!
# Proportionality from residual products

For a family of complex block matrices the joint range hypothesis is imposed on the
entire direct sum. The two applications use the same reversed-pair trace test.
-/

namespace Holant.Residual
open Matrix

variable {α I : Type*} {V : α → Type*} [∀ a, Fintype (V a)]

/-- Action on the direct product of sector spaces. For finitely many sectors
this product is the usual direct sum. -/
noncomputable def act (M : Blocks V) :
    (∀ a, V a → ℂ) →ₗ[ℂ] (∀ a, V a → ℂ) where
  toFun x a := M a *ᵥ x a
  map_add' x y := funext fun a => Matrix.mulVec_add (M a) (x a) (y a)
  map_smul' c x := funext fun a => Matrix.mulVec_smul (M a) c (x a)

def GlobalRanges (F : I → Blocks V) : Prop :=
  (⨆ i, LinearMap.range (act (F i))) = ⊤

variable {F G : I → Blocks V}

theorem GlobalRanges.component (hr : GlobalRanges F) (a : α) :
    JointRanges (fun i => F i a) := by
  classical
  let L := ⨆ i, LinearMap.range (F i a).mulVecLin
  have he (v : ∀ b, V b → ℂ) : v a ∈ L := by
    have hv : v ∈ ⨆ i, LinearMap.range (act (F i)) := hr.symm ▸ Submodule.mem_top
    refine Submodule.iSup_induction _ (motive := fun x => x a ∈ L) hv ?_ L.zero_mem ?_
    · rintro i _ ⟨x, rfl⟩
      exact Submodule.mem_iSup_of_mem i ⟨x a, rfl⟩
    · exact fun _ _ h k => L.add_mem h k
  apply eq_top_iff.mpr
  intro u _
  simpa only [Pi.single_eq_same] using he (Pi.single a u)

variable [∀ a, DecidableEq (V a)]

omit [∀ a, Fintype (V a)] in
theorem sector_one_mem_span (h : 1 ∈ Submodule.span ℂ (Set.range F)) (a : α) :
    1 ∈ Submodule.span ℂ (Set.range fun i => F i a) := by
  let L := Submodule.span ℂ (Set.range fun i => F i a)
  suffices he : ∀ M ∈ Submodule.span ℂ (Set.range F), M a ∈ L from he 1 h
  intro M hm
  induction hm using Submodule.span_induction with
  | mem _ he =>
    obtain ⟨i, rfl⟩ := he
    exact Submodule.subset_span (Set.mem_range_self i)
  | zero => exact L.zero_mem
  | add _ _ _ _ hx hy => exact L.add_mem hx hy
  | smul c _ _ hx => exact L.smul_mem c hx

/-- Two original indices, before they are identified in the sum. -/
noncomputable def products (F G : I → Blocks V) : I × I → Blocks V :=
  fun p a => F p.1 a * G p.2 a

noncomputable def adjoints (F : I → Blocks V) : I → Blocks V :=
  fun i a => (F i a)ᴴ

def diagonalLabels (i : I) := (i, i)

variable [Fintype I]

/-- Test (R), expressed on the two original families without an adjoint operation.
Only the reversed pair of indices is tested, for each ordered pair. -/
def ReversedTest (F G : I → Blocks V) : Prop :=
  FullSum diagonalLabels (products F G) → ∀ a i j,
    TraceLaw (normalize diagonalLabels (products F G) (i, j) a)
             (normalize diagonalLabels (products F G) (j, i) a)

theorem Controls.reversedTest (h : Controls diagonalLabels (products F G)) :
    ReversedTest F G := fun hu a i j => (h hu a (i, j)).1 (j, i)

theorem ReversedTest.on_block (h : ReversedTest F (adjoints F))
    (hr : ∀ a, JointRanges (fun i => F i a)) (a : α) :
    ReversedTrace (fun i => F i a) := by
  have hu : FullSum diagonalLabels (products F (adjoints F)) :=
    fun b => (hr b).isUnit
  exact h hu a

variable [∀ a, Nonempty (V a)]

/-- Common end of the proportionality arguments in Lemmas 13.4 and 20.5. -/
theorem ReversedTest.proportional (h : ReversedTest F (adjoints F)) (hr : GlobalRanges F)
    (a : α) {i : I} (hi : F i a ≠ 0) :
    IsUnit (F i a) ∧ ∀ j, ∃ c : ℂ, F j a = c • F i a :=
  (h.on_block hr.component a).proportional (hr.component a) hi

theorem ReversedTest.scalar (h : ReversedTest F (adjoints F))
    (h1 : 1 ∈ Submodule.span ℂ (Set.range F)) (a : α) (i : I) :
    ∃ c : ℂ, F i a = c • (1 : Matrix (V a) (V a) ℂ) :=
  (h.on_block (fun b => jointRanges_of_one_mem_span (sector_one_mem_span h1 b)) a).scalar
    (sector_one_mem_span h1 a) i

/-- The second consequence of the bounded tests, assuming the exposed family and
its adjoint can be used together. -/
theorem proportional_from_test {available : Set ((I → Blocks V) × (I → Blocks V))}
    (htest : ∀ P ∈ available, ReversedTest P.1 P.2)
    (hadj : (F, adjoints F) ∈ available) (hr : GlobalRanges F) (a : α) {i : I}
    (hi : F i a ≠ 0) : IsUnit (F i a) ∧ ∀ j, ∃ c : ℂ, F j a = c • F i a :=
  ReversedTest.proportional (F := F) (htest (F, adjoints F) hadj) hr a (i := i) hi

/-- The first route, via maximality, before passing to the bounded tests. -/
theorem test_from_maximality [Fintype α] [DecidableEq α] {K : Subfield ℂ}
    {S : Set (I × I → Blocks V)}
    (hk : ∀ T ∈ S, ∀ ij, BlocksOver K (T ij))
    (hr : ∀ T ∈ rightPowerExtensions K diagonalLabels S,
      1 ∈ Submodule.span ℂ (Set.range T) → TraceRankBound (sectorAlgebra T))
    (ht : products F G ∈ targetClosure S) : ReversedTest F G :=
  (controls_of_maximality hk hr ht).reversedTest

end Holant.Residual
