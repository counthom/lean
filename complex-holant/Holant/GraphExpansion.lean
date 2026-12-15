import Holant.GraphPeriods
import Holant.GraphDivisors

/-!
# Weighted walk formulas

An index in the outer sum stores a path ending at a walk leaf.
The inner index is one actual, consistent assignment at that leaf.
The empty index type represents a witnessed zero.
-/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica Layout Layout.Compression Layout.Network

variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q r : Port}
    {ps qs rs xs ys : List Port} {ls ms : List LineType}
    {X : Type} [Fintype X]

namespace Diagram
variable {D : Diagram X}
open Measurement Compression.Fusion
variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {v : J → J ⊕ J → ℤ}
    {d : Device k Γ p.wire v}
variable {P : Policy k Γ v ps} {full : Bool}
variable {m n : ℕ} {T : Diagram X}

structure Expansion (k : Subfield ℂ) (Γ : Menu) (X : Type) [Fintype X] where
  Path : Type
  [finite : Fintype Path]
  graph : Path → Diagram X
  leaf : ∀ i, WalkSum k Γ (graph i)
  divisor : Path → ℕ

attribute [instance] Expansion.finite

namespace Expansion
variable {a : ℕ} (f : Expansion k Γ X)

abbrev Terms := Σ i, (f.leaf i).Assignments

def value := ∑ i, (f.leaf i).eval / (f.divisor i : ℂ)

theorem formula :
    (∑ z : f.Terms, (f.leaf z.1).term z.2 / (f.divisor z.1 : ℂ)) = f.value := by
  rw [Fintype.sum_sigma,value]
  apply Finset.sum_congr rfl
  intro i _
  exact (Finset.sum_div Finset.univ (f.leaf i).term (f.divisor i : ℂ)).symm

def count := ∑ i, Fintype.card (f.leaf i).Assignments

structure Bound (a n : ℕ) : Prop where
  size : f.count ≤ 4 ^ n
  left : ∀ i, (f.graph i).budget ≤ n
  allowed : ∀ i, Denominator a (n - (f.graph i).budget) (f.divisor i)

variable {f}

theorem Bound.more (h : f.Bound a m) (l : m ≤ n) : f.Bound a n :=
  ⟨h.size.trans (Nat.pow_le_pow_right (by decide) l),fun i => (h.left i).trans l,
    fun i => (h.allowed i).enlarge (Nat.sub_le_sub_right l _)⟩

theorem Bound.terms (h : f.Bound a n) : Fintype.card f.Terms ≤ 4 ^ n :=
  Fintype.card_sigma.trans_le h.size

theorem Bound.divisors (h : f.Bound a n) (i : f.Path) : Denominator a n (f.divisor i) :=
  (h.allowed i).enlarge (Nat.sub_le _ _)

theorem Bound.periods (h : f.Bound a n) (i : f.Path) : (f.leaf i).periods ≤ 2 * n :=
  (f.leaf i).periods_le.trans (Nat.mul_le_mul_left 2 (h.left i))

def empty : Expansion k Γ X :=
  ⟨Empty,Empty.elim,(fun i => nomatch i),Empty.elim⟩

def single (w : WalkSum k Γ D) : Expansion k Γ X := ⟨Unit,fun _ => D,fun _ => w,fun _ => 1⟩

theorem value_empty : (empty (k := k) (Γ := Γ) (X := X)).value = 0 := by
  unfold value empty
  exact Fintype.sum_empty _

theorem value_single (w : WalkSum k Γ D) : (single w).value = w.eval := by
  change (∑ _ : Unit, w.eval / ((1 : ℕ) : ℂ)) = w.eval
  simp

theorem bound_empty : (empty (k := k) (Γ := Γ) (X := X)).Bound a n := by
  refine ⟨?_,(fun i => nomatch i),(fun i => nomatch i)⟩
  unfold count empty
  apply le_trans (Fintype.sum_empty _).le
  exact Nat.zero_le _

theorem bound_single (w : WalkSum k Γ D) : (single w).Bound a D.budget := by
  refine ⟨?_,fun _ => le_rfl,fun _ => Denominator.one⟩
  change (∑ _ : Unit, Fintype.card w.Assignments) ≤ _
  rw [Fintype.sum_unique]
  exact w.count.trans (Nat.pow_le_pow_left (by decide) _)

end Expansion
end Diagram
end Holant.Tower
