import Holant.InstanceCalculation
import Holant.GraphFlatten

/-!
# An explicit finite sum of weighted walk products for an unsigned input

The summands are indexed by paths of the actual calculation and active
assignments at their leaves. There is a common integer clearing every
division made in recovering a single copy.
-/

open Matrix
noncomputable section
namespace Holant
open Classical Layout Layout.Compression Replica Tower

variable {I X E : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    [Fintype X] [Fintype E] {F : Finset (Signature I)} {k : Subfield ℂ}
    {Γ Δ : Menu} {ps qs : List Tower.Port} {ms : List LineType} {n m : ℕ}
open Measurement
variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {v : J → J ⊕ J → ℤ}
    {P : Policy k Γ v ps}

namespace Instance
variable {H : Instance F X E}

def budget (_H : Instance F X E) := Fintype.card E * Diagram.units (Fintype.card I)

namespace Tree

def expansion : Tree P H → Diagram.Expansion k Γ X
  | .zero _ _ _ _ => .empty
  | .run _ _ _ _ t => t.expand

variable (t : Tree P H)

theorem value_expansion : t.expansion.value = t.eval := by
  cases t with
  | zero => exact Diagram.Expansion.value_empty
  | run _ _ _ _ u => exact u.value_expand

theorem formula :
    (∑ z : t.expansion.Terms, (t.expansion.leaf z.1).term z.2 /
      (t.expansion.divisor z.1 : ℂ)) = H.value :=
  t.expansion.formula.trans (t.value_expansion.trans t.correct)

theorem bounds (s : ∀ p ∈ ps, p.size ≤ Fintype.card I) :
    t.height ≤ 2 * H.budget + 1 ∧ t.expansion.Bound (Fintype.card I) H.budget := by
  cases t with
  | zero => exact ⟨Nat.zero_le _,Diagram.Expansion.bound_empty⟩
  | @run y l a V J L g u =>
    let T := (H.diagram y).converted V J L
    have h : Diagram.SupportedOn k Γ ps T := ⟨g.available,g.types⟩
    have m : T.budget ≤ H.budget := h.budget s
    have b : u.height ≤ 2 * T.budget := u.tight
    exact ⟨Nat.add_le_add_right (b.trans (Nat.mul_le_mul_left 2 m)) 1,
      (u.bound_expand s).more m⟩

/-- All four bounds are uniform over all trees built with the policy. -/
structure Formula : Prop where
  evaluation : t.eval = H.value
  sum : (∑ z : t.expansion.Terms, (t.expansion.leaf z.1).term z.2 /
      (t.expansion.divisor z.1 : ℂ)) = H.value
  depth : t.height ≤ 2 * H.budget + 1
  terms : Fintype.card t.expansion.Terms ≤ 4 ^ H.budget
  divisors : ∀ i, Diagram.Denominator (Fintype.card I) H.budget (t.expansion.divisor i)
  periods : ∀ i, (t.expansion.leaf i).periods ≤ 2 * H.budget

theorem specification (s : ∀ p ∈ ps, p.size ≤ Fintype.card I) : t.Formula :=
  let b := t.bounds s
  ⟨t.correct,t.formula,b.1,b.2.terms,b.2.divisors,b.2.periods⟩

end Tree
end Instance
end Holant
