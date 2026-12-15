import Holant.UniformWitness
import Holant.UniformEstimates

/-!
# Nonzero terms in the final expansion

A nonzero sum has a witness. Different terms may cancel. There is an
equivalence for each individual term, including all of its active traces.
-/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement Layout Reversed
variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q : Port}
    {ps qs rs xs ys : List Port} {ls ms ns : List LineType} {d : ℕ}
variable {X : Type} [Fintype X] {D : Diagram X} {m n a b : ℕ}
open Compression Network Network.Faces

namespace Diagram
open Network.Analysis

namespace WalkSum
variable (w : WalkSum k Γ D) (t : w.Assignments)

theorem term_ne : w.term t ≠ 0 ↔
    ∀ z : ActiveWalks w.stable t, walkValue w.stable t z ≠ 0 :=
  nonzero_formula w.stable t

theorem units :
    FixedUnits (w.display.expose D.state) (selected t.val) :=
  Frozen.invertible w.minimum w.regular (Valid.admissible t)

end WalkSum

namespace Expansion
variable (u : Expansion k Γ X)

def Survives (i : u.Terms) : Prop :=
  let w := u.leaf i.1
  ∀ z : ActiveWalks w.stable i.2, walkValue w.stable i.2 z ≠ 0

theorem surviving_iff (s : u.Shape n m) (i : u.Terms) :
    u.Survives i ↔ (u.leaf i.1).term i.2 / (u.divisor i.1 : ℂ) ≠ 0 := by
  have g : (u.divisor i.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (s.positive i.1).ne'
  rw [div_ne_zero_iff, and_iff_left g]
  exact ((u.leaf i.1).term_ne i.2).symm

theorem survives (h : u.traceSum ≠ 0) : ∃ i, u.Survives i := by
  obtain ⟨i,_,v⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨i,((u.leaf i.1).term_ne i.2).mp ?_⟩
  exact fun g => v (by rw [g,zero_div])

end Expansion
end Diagram

namespace UniformProgram
variable [DecidableEq X] {p : UniformProgram k Γ ps [] d}
    {u : Diagram.Expansion k p.finish X}

theorem Computes.witness (h : p.Computes D m u) (v : D.scalar ≠ 0) :
    ∃ i : u.Terms, u.Survives i ∧
      FixedUnits ((u.leaf i.1).display.expose (u.graph i.1).state) (selected i.2.val) := by
  obtain ⟨i,a⟩ := u.survives (h.correct.trans_ne v)
  exact ⟨i,a,(u.leaf i.1).units i.2⟩

end UniformProgram
end Holant.Tower
