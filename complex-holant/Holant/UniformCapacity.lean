import Holant.UniformFactors

/-! # A ceiling on wire dimensions and joint choices fixed by the program -/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement Layout Reversed
variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q : Port}
    {ps qs rs xs ys : List Port} {ls ms ns : List LineType} {d : ℕ}
variable {X : Type} [Fintype X] {D : Diagram X} {m n a b : ℕ}
open Compression Network Network.Faces

namespace UniformProgram

def width (ps : List Port) (ls : List LineType) :=
  max 1 ((ps ++ ls.map LineType.port).toFinset.sup Port.size)

def peak : {Γ : Menu} → {ps : List Port} → {ls : List LineType} → {d : ℕ} →
    UniformProgram k Γ ps ls d → ℕ
  | _,ps,ls,_, .leaf _ _ => width ps ls
  | _,_,_,_, @UniformProgram.split _ _ _ xs ys ls _ _ p _ _ _ _ _ _ r =>
      max (width (xs ++ p :: ys) ls) r.peak
  | _,_,_,_, @UniformProgram.measure _ _ _ ps _ _ ls _ _ _ _ _ _ _ _ _ _ _ _ _ _ r =>
      max (width ps ls) r.peak

theorem width_le (p : UniformProgram k Γ ps ls d) : width ps ls ≤ p.peak := by
  cases p with
  | leaf => exact Nat.le_refl _
  | split => exact le_max_left _ _
  | measure => exact le_max_left _ _

theorem positive (p : UniformProgram k Γ ps ls d) : 0 < p.peak :=
  Nat.zero_lt_one.trans_le ((le_max_left _ _).trans p.width_le)

theorem sizes (h : Diagram.Input k Γ ps ls D) (u : width ps ls ≤ a) (e : D.E) :
    (D.W e).size ≤ a := by
  have t := List.mem_append.mpr (Schedule.known h e)
  exact (Finset.le_sup (f := Port.size) (List.mem_toFinset.mpr t)).trans
    ((le_max_right _ _).trans u)

end UniformProgram

namespace Schedule.Placement
variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {v : J → J ⊕ J → ℤ}
    {s : Schedule k Γ v ps rs qs b} {p : s.Placement ls D ns}
    [DecidableEq X] (r : p.Step m) (h : ∀ i, (D.W i).size ≤ a)
include h

theorem ways : Fintype.card r.Passed ≤ a ^ Fintype.card D.E := by
  rw [Fintype.card_congr (s.sortEdges ls D)]
  refine r.count (fun i => ?_) (fun i => h i.val)
  rw [← s.device_eq ls D]
  exact h i.val

theorem factors (z : 0 < a) (i : r.Passed) :
    FactorBound a (Fintype.card D.E) (r.amount i) := by
  rw [Fintype.card_congr (s.sortEdges ls D)]
  refine r.factor i z (fun j => ?_)
  rw [← s.device_eq ls D]
  exact h j.val

end Schedule.Placement
end Holant.Tower
