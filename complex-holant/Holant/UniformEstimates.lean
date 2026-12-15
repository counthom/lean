import Holant.UniformCounts

/-! # Closed numerical estimates for an execution of the fixed program -/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement Layout Reversed
variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q : Port}
    {ps qs rs xs ys : List Port} {ls ms ns : List LineType} {d : ℕ}
variable {X : Type} [Fintype X] {D : Diagram X} {m n a b : ℕ}
open Compression Network Network.Faces

/-- Here a is the maximum physical port dimension, b the number of stages
and n the number of original edges. Each path stops at a residual walk graph. -/
structure Diagram.Expansion.Estimates (u : Diagram.Expansion k Γ X) (a b n : ℕ) : Prop where
  paths : Fintype.card u.Path ≤ a ^ ((2 ^ b - 1) * n)
  terms : Fintype.card u.Terms ≤ a ^ ((2 ^ (b + 1) - 1) * n)
  divisors : ∀ i, FactorBound a ((2 ^ b - 1) * n) (u.divisor i)
  periods : ∀ i, (u.leaf i).periods ≤ 2 ^ (b + 1) * n * (a - 1)
  width : ∀ i e, ((u.graph i).W e).size ≤ a

namespace UniformProgram
variable [DecidableEq X] {p : UniformProgram k Γ ps [] d}
    {u : Diagram.Expansion k p.finish X}

theorem Computes.estimates (h : p.Computes D m u) :
    u.Estimates p.peak d (Fintype.card D.E) := by
  have n := h.cost
  refine ⟨n.paths,?_,n.factors,?_,n.width⟩
  · have v : 2 ^ (d+1) - 1 = 2 ^ d - 1 + 2 ^ d := by
      have t : 0 < 2 ^ d := by positivity
      rw [pow_succ]
      omega
    rw [v,add_mul]
    exact n.terms p.positive h.shape
  intro i
  rw [pow_succ',mul_assoc 2 (2 ^ d)]
  exact n.periods h.shape i

end UniformProgram
end Holant.Tower
