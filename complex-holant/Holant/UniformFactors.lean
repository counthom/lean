import Holant.UniformExpansion

/-! # Counting the choices and bounding the integer in one mixed measurement -/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement Layout Reversed
variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q : Port}
    {ps qs rs xs ys : List Port} {ls ms ns : List LineType} {d : ℕ}

structure FactorBound (a n b : ℕ) : Prop where
  positive : 0 < b
  le : b ≤ a ^ n
  divides : b ∣ a.factorial ^ n

namespace FactorBound
variable {a m n b c : ℕ}

theorem one : FactorBound a 0 1 := ⟨Nat.one_pos,by simp,one_dvd _⟩

theorem more (x : FactorBound a m b) (p : 0 < a) (l : m ≤ n) : FactorBound a n b :=
  ⟨x.positive,x.le.trans (Nat.pow_le_pow_right p l),dvd_trans x.divides (pow_dvd_pow _ l)⟩

theorem mul (x : FactorBound a m b) (y : FactorBound a n c) :
    FactorBound a (m + n) (b * c) := by
  refine ⟨Nat.mul_pos x.positive y.positive,?_,?_⟩
  · rw [pow_add]
    exact Nat.mul_le_mul x.le y.le
  rw [pow_add]
  exact mul_dvd_mul x.divides y.divides

end FactorBound
end Holant.Tower

namespace Holant.Layout.Network.Faces
open Classical Replica Residual Compression Tower Measurement Measurement.Device
open Residual.Scaling.Words
variable {Γ : Menu} {k : Subfield ℂ} {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {v : J → J ⊕ J → ℤ}
    {M I : Type} {q : I → Port}
    (g : ∀ j, Device k Γ (q j).wire v) (t : M → I)

variable {U X : Type} [Fintype M] [DecidableEq M] [Fintype U] [DecidableEq U] [Fintype X] {S : U → Edge}
    {G : X → Ports (M ⊕ U)} {x : State (oldInput q t (physicalTypes S)) G}
    {u : State (newInput g t (physicalTypes S)) (Sheets.portList (J ⊕ J) G)}
    {c : Compression.Closed G}
variable [Fintype I] [DecidableEq I] [DecidableEq X]
    {m : ℕ} {ls : List LineType} {ps : List Port} {f : FramesAt S}
open Measurement.Closing

theorem section_count {E : Type} [Fintype E] [DecidableEq E] (T : E → Edge) {a : ℕ}
    (v : ∀ i, (T i).port.size ≤ a) : Fintype.card (Sections T) ≤ a ^ Fintype.card E := by
  unfold Sections
  rw [Fintype.card_pi,← Finset.card_univ,← Finset.prod_const]
  refine Finset.prod_le_prod fun i _ => ?_
  let l (j : (T i).sectors.I) : Σ j, (T i).sectors.V j := ⟨j,Classical.arbitrary _⟩
  exact (Fintype.card_le_of_injective l (fun _ _ h => congrArg Sigma.fst h)).trans
    ((T i).sectors.card.trans_le (v i))

namespace Round
variable {g t} (r : Round g t c x f ps ls m) {a : ℕ}

theorem count (h : ∀ i, (q (t i)).size ≤ a) (w : ∀ i, (S i).port.size ≤ a) :
    Fintype.card r.Passed ≤ a ^ Fintype.card (M ⊕ U) := by
  apply (Fintype.card_subtype_le _).trans
  rw [Fintype.card_prod,Fintype.card_sum,pow_add]
  exact Nat.mul_le_mul (section_count (oldBank g t) h) (section_count S w)

theorem factor (i : r.Passed) (p : 0 < a) (h : ∀ i, (q (t i)).size ≤ a) :
    FactorBound a (Fintype.card (M ⊕ U)) (r.amount i) := by
  let L := (r.pairs i.val.1).plan.starts
  have n : Fintype.card L ≤ Fintype.card (M ⊕ U) := by
    rw [Fintype.card_sum]
    exact (Fintype.card_subtype_le _).trans (Nat.le_add_right _ _)
  have f (j : L) : Fintype.card ((g (t j.val)).D (i.val.1 j.val)) ≤ a :=
    (Diagram.MeasuredStep.dim_le (p := q (t j.val)) (g (t j.val)) _).trans (h _)
  apply FactorBound.more (m := Fintype.card L) _ p n
  refine ⟨r.amount_pos i,?_,?_⟩
  · rw [← Finset.card_univ,← Finset.prod_const]
    exact Finset.prod_le_prod fun j _ => f j
  rw [← Finset.card_univ,← Finset.prod_const]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun j _ => Nat.dvd_factorial Fintype.card_pos (f j)

end Round
end Holant.Layout.Network.Faces
