import Holant.SignedInstance
import Holant.SignedLibrary

/-! # The formula for one instance over a signed menu -/

open Matrix
noncomputable section
namespace Holant
open Classical Layout Layout.Compression Replica Tower

variable {X E : Type} [Fintype X] [Fintype E] {k : Subfield ℂ}
    {Γ Δ Ω : Menu} {ps qs rs : List Tower.Port} {d n : ℕ}
open Measurement
variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {v : J → J ⊕ J → ℤ}
    {P : Policy k Δ v ps}

namespace SignedInstance
variable {H : SignedInstance Γ X E}

structure Tree (P : Policy k Δ v ps) (H : SignedInstance Γ X E) where
  y : State H.types H.ports
  limit : Compression.Limit H.diagram.state y
  calculation : Diagram.Calculation P false (H.diagram.move y)

theorem tree [IsAlgClosed k] [ConjField k] (e : Passage k Γ Δ) (s : Menu.ports Γ ⊆ ps)
    (P : Policy k Δ v ps) (H : SignedInstance Γ X E) : Nonempty (Tree P H) := by
  obtain ⟨y,h,g,_⟩ := H.supported.passage e
  have a : Diagram.SupportedOn k Δ ps (H.diagram.move y) := ⟨g.1,fun i => s (g.2 i)⟩
  exact ⟨y,h,(Diagram.calculate P false _ a).some⟩

namespace Tree
variable (t : Tree P H)

abbrev expansion := t.calculation.expand

theorem correct : t.calculation.eval = H.value :=
  t.calculation.correct.trans ((t.limit.value H.closed).trans H.scalar)

theorem formula :
    (∑ z : t.expansion.Terms, (t.expansion.leaf z.1).term z.2 /
      (t.expansion.divisor z.1 : ℂ)) = H.value :=
  t.expansion.formula.trans (t.calculation.value_expand.trans t.correct)

theorem bound (u : ∀ p ∈ ps, p.size ≤ d) :
    t.calculation.height ≤ 2 * H.diagram.budget + 1 ∧ t.expansion.Bound d H.diagram.budget :=
  ⟨t.calculation.tight,t.calculation.bound_expand u⟩

structure Formula (d : ℕ) : Prop where
  value : t.calculation.eval = H.value
  sum : (∑ z : t.expansion.Terms, (t.expansion.leaf z.1).term z.2 /
      (t.expansion.divisor z.1 : ℂ)) = H.value
  height : t.calculation.height ≤ 2 * H.diagram.budget + 1
  terms : Fintype.card t.expansion.Terms ≤ 4 ^ H.diagram.budget
  divisors : ∀ i, Diagram.Denominator d H.diagram.budget (t.expansion.divisor i)
  periods : ∀ i, (t.expansion.leaf i).periods ≤ 2 * H.diagram.budget

theorem specification (u : ∀ p ∈ ps, p.size ≤ d) : t.Formula d :=
  let b := t.bound u
  ⟨t.correct,t.formula,b.1,b.2.terms,b.2.divisors,b.2.periods⟩

end Tree
end SignedInstance
end Holant
