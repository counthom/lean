import Holant.GraphBudget

/-! # A valid word at a leaf is determined by one sector per edge -/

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
open Network.Analysis Holant.Layout.Path
namespace WalkSum
variable (w : WalkSum k Γ D)

abbrev Assignments := Valid (R := D.EdgesOf w.sectors) (N := w.display.node) D.closed w.target

abbrev wiring : Network.Closed (D.EdgesOf w.sectors) w.display.node := D.closed

def colours (t : w.Assignments) (e : D.E) : (w.sectors e).I :=
  w.wiring.chosen (selected t.val) (e,true)

theorem read (t : w.Assignments) (i : D.E × Bool) :
    w.wiring.chosen (selected t.val) i = w.colours t i.1 := by
  rcases i with ⟨e,b⟩
  cases b
  · exact (t.property e).symm
  rfl

theorem colours_injective : Function.Injective w.colours := by
  intro t u e
  apply Subtype.ext
  funext i
  apply Subtype.ext
  apply (w.display.p i).place.symm.injective
  funext j
  have g : w.wiring.chosen (selected t.val) = w.wiring.chosen (selected u.val) := by
    funext a
    rw [w.read,w.read,e]
  exact ((w.wiring.at_slot t.val i j).symm.trans (congrFun g _)).trans
    (w.wiring.at_slot u.val i j)

theorem sector_card (e : D.E) : Fintype.card (w.sectors e).I ≤ (D.W e).size := by
  let f (i : (w.sectors e).I) : Σ i, (w.sectors e).V i := ⟨i,Classical.arbitrary _⟩
  exact (Fintype.card_le_of_injective f (fun _ _ h => congrArg Sigma.fst h)).trans_eq
    (w.sectors e).card

theorem count : Fintype.card w.Assignments ≤ 2 ^ D.budget := by
  apply (Fintype.card_le_of_injective _ w.colours_injective).trans
  rw [Fintype.card_pi,budget,← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun i _ => (w.sector_card i).trans (units_pow _)

abbrev term (t : w.Assignments) := formula w.stable t

theorem sum : (∑ t, w.term t) = w.eval := rfl

end WalkSum
end Diagram
end Holant.Tower
