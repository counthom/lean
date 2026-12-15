import Holant.GraphChoices

/-!
# Substitution of the fixed local pairs in a closed contraction

The scalar can depend on the complete word. Each pair matrix is
indexed just by its slot pair and the sectors at those two slots.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Network
open Classical Replica Residual
variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k k' : Subfield ℂ} {Γ : Menu} {x y : Data R N}

structure Factors (y : Data R N) where
  bases : ∀ i, (words y i).Frames
  pairs : ∀ i, SectorWords.FixedPairs (bases i)

def Paired.factors (h : Paired y) : Factors y where
  bases i := (h i).choose
  pairs i := (h i).choose_spec.some

abbrev LiveChoice (y : Data R N) := ∀ i, Active y i
abbrev selected (t : LiveChoice y) : Choice N := fun i => (t i).val

namespace Factors
variable (d : Factors y) (t : LiveChoice y)

abbrev indices (i : X) (j : (N i).I) := ∀ l, (d.bases i).dims (t i) j l

def weight (i : X) (z : ∀ j, d.indices t i j) :=
  ∏ p ∈ oriented (N i).I,
    (d.pairs i).M p ((N i).sector (selected t i) p.1) ((N i).sector (selected t i) (other p).1)
      (z p.1 p.2) (z (other p).1 (other p).2)

def legs : Frames R N (d.indices t) := fun i j =>
  target R N i (selected t i) j * ((d.bases i).bases (t i) j).cols

def scalar := ∏ i, (d.pairs i).scale (t i)

theorem nonzero : d.scalar t ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => (d.pairs i).nonzero (t i)

theorem vertex (i : X) : full R N y i (selected t i) =
    across (d.legs t i) *ᵥ ((d.pairs i).scale (t i) • d.weight t i) := by
  let L : ∀ j, Matrix (letter R N i (selected t i) j) (d.indices t i j) ℂ :=
    fun j => ((d.bases i).bases (t i) j).cols
  have he : row R N y i (selected t i) =
      across L *ᵥ ((d.pairs i).scale (t i) • d.weight t i) := by
    funext z
    exact (d.pairs i).reconstruct (t i) z
  rw [full,he,mulVec_mulVec,across_mul]
  rfl

def sum (c : Closed R N) :=
  ∑ z : ∀ i j, d.indices t i j, (∏ i, d.weight t i (z i)) * c.bonds (vectors (d.legs t) z)

theorem evaluation (c : Closed R N) : numerical y (selected t) = d.scalar t * d.sum t c := by
  rw [numerical]
  simp_rw [d.vertex]
  rw [c.expand,sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by
    simp only [Pi.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,scalar,mul_assoc]

end Factors
end Holant.Layout.Network
