import Holant.TraceGroupSimple

/-!
# Trace-orthogonal representatives

A subspace invariant under every visible lift has finite orbit. Distinct
translates give linearly independent matrices in the original matrix space.
-/

open Matrix
open scoped Pointwise
noncomputable section
namespace Holant.Visibility
open Classical Module
variable {A : Type} [Fintype A] [DecidableEq A] {C : Context A} {e s t m n : Sq A}
  {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Action C V}

namespace Focus
variable {F : Focus ρ}

omit [DecidableEq A] in
theorem independent {I : Type} (x y : I → Sq A)
    (diag : ∀ i, (y i * x i).trace ≠ 0)
    (off : ∀ i j, i ≠ j → (y i * x j).trace = 0) : LinearIndependent ℂ x := by
  rw [linearIndependent_iff']
  intro s f z i hi
  let L := (Matrix.traceLinearMap A ℂ ℂ).comp (LinearMap.mulLeft ℂ (y i))
  have p := congrArg L z
  rw [map_zero,map_sum,Finset.sum_eq_single_of_mem i hi,map_smul] at p
  · exact (mul_eq_zero.mp p).resolve_right (diag i)
  intro j _ n
  rw [map_smul]
  exact smul_eq_zero_of_right _ (off i j n.symm)

theorem orbit_finite [FiniteDimensional ℂ V] {U : Submodule ℂ F.space}
    (h : ∀ (g : F.group) m, F.Lift g.val m → m.trace ≠ 0 → ∀ x ∈ U, g.val x ∈ U) :
    (orbit F.group U).Finite := by
  have stable (g : F.group) (m) (l : F.Lift g.val m) (t : m.trace ≠ 0) :
      move g U = U := by
    refine Submodule.eq_of_le_of_finrank_le ?_ (g.val.submoduleMap U).finrank_eq.le
    rintro _ ⟨x,hx,rfl⟩
    exact h g m l t x hx
  let I := orbit F.group U
  have rep (i : I) : ∃ g : F.group, move g U = i.val := i.property
  choose g e using rep
  choose x l using (fun i => (g i).property : ∀ i : I, ∃ m, F.Lift (g i).val m)
  choose y k r _ using fun i => (l i).inverse
  apply Set.finite_coe_iff.mp
  apply LinearIndependent.finite (R := ℂ) (f := x)
  refine independent x y (fun i => by rw [r]; exact F.trace) ?_
  intro i j n
  by_contra z
  have p := stable ((g i)⁻¹*g j) _ ((k i).mul (l j)) z
  apply n
  apply Subtype.ext
  rw [← e,← e]
  have q := congrArg (move (g i)) p
  rw [move_mul,mul_inv_cancel_left] at q
  exact q.symm

end Focus
end Holant.Visibility
