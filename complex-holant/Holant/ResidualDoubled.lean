import Holant.ResidualTripleRank

/-!
# Doubling the joint marginal of two disjoint groups

The tested sector family on the first doubled group gives a one-sector
triangle. Closing the other groups against their trace vectors recovers
the two smaller marginals. Their leg dimensions bound the joint one.
-/

namespace Holant.Residual
open Matrix Classical
open scoped ComplexOrder
noncomputable section

variable {A B C I : Type}

def doubleTriple (H : Sq (A × B × C)) : Matrix ((A × A) × B × B) (C × C) ℂ :=
  of fun i j => H (i.1.1, i.2.1, j.1) (i.1.2, i.2.2, j.2)

variable [Fintype B] [Fintype C]

def dropRight (H : Sq (A × B × C)) : Sq (A × B) :=
  of fun i j => ∑ s, H (i.1, i.2, s) (j.1, j.2, s)

def dropMiddle (H : Sq (A × B × C)) : Sq (A × C) :=
  of fun i j => ∑ s, H (i.1, s, i.2) (j.1, s, j.2)

theorem first_gram (H : Sq (A × B × C)) :
    firstMode (doubleTriple H) * (firstMode (doubleTriple H))ᴴ = doubled H * (doubled H)ᴴ := by
  ext i j
  rw [mul_apply, mul_apply]
  exact Fintype.sum_equiv (Equiv.prodProdProdComm B B C C) _ _ fun _ => rfl

omit [Fintype B] in
theorem double_dropRight (H : Sq (A × B × C)) :
    closeThird (doubleTriple H) (flat 1) = doubled (dropRight H) := by
  ext
  simp [closeThird, doubleTriple, flat, mulVec, dotProduct, Fintype.sum_prod_type, one_apply,
    doubled, dropRight]

omit [Fintype C] in
theorem double_dropMiddle (H : Sq (A × B × C)) :
    closeMiddle (doubleTriple H) (flat 1) = doubled (dropMiddle H) := by
  ext
  simp [closeMiddle, doubleTriple, flat, Fintype.sum_prod_type, one_apply, doubled, dropMiddle]

theorem partial_dropRight (H : Sq (A × B × C)) :
    partialLeft (dropRight H) = partialLeft H := by
  ext
  simp only [partialLeft, dropRight, of_apply, Fintype.sum_prod_type]

theorem partial_dropMiddle (H : Sq (A × B × C)) :
    partialLeft (dropMiddle H) = partialLeft H := by
  ext
  simp only [partialLeft, dropMiddle, of_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

variable [Fintype A] [DecidableEq A] [Nonempty A] {H : Sq (A × B × C)}

omit [Fintype C] in
theorem doubled_ne {N : Sq (A × B)} (hu : IsUnit (partialLeft N)) : doubled N ≠ 0 := by
  intro he
  apply hu.ne_zero
  rw [partialLeft_act, he]
  ext
  simp [Holant.act, square]

/-- The projections from the doubled triangle are tested after
multiplication by the first Gram matrix and inverse realignment. -/
def TestedDoubled (G : I → Sq (A × A)) (H : Sq (A × B × C)) : Prop :=
  ∃ (d : PairData (A × A) (B × B)) (W : Matrix (C × C) d.d.aux ℂ),
    Frame W ∧ doubleTriple H = d.mat * Wᴴ ∧
    ∀ x, realigned (pieceProj d.L x * (doubled H * (doubled H)ᴴ)) ∈ Set.range G

variable [Fintype I] {G : I → Sq (A × A)}

theorem TestedDoubled.rank_bound (h : TestedDoubled G H) (hf : ReversedTrace G)
    (d : PairBlock H) (hu : IsUnit (partialLeft H)) :
    (doubled H).rank ≤ (doubled (dropRight H)).rank * (doubled (dropMiddle H)).rank := by
  obtain ⟨e, W, hw, he, ht⟩ := h
  have hh := first_gram H
  rw [he] at hh
  have hunit : IsUnit (realigned (firstMode (e.mat * Wᴴ) * (firstMode (e.mat * Wᴴ))ᴴ)) := by
    rw [hh]
    exact d.diagonal_unit hu
  have hactive := single_doubled_sector hf hunit
    (fun x => (piece_frame e.left_frame x).proj.idem)
    (fun _ _ hne => pieceProj_other e.left_frame hne)
    (e.first_total W) (fun x => by rw [hh]; exact ht x)
  obtain ⟨x, _, hx⟩ := hactive
  have hs : Subsingleton e.d.X := ⟨fun i j =>
    (hx i (e.first_active hw i)).trans (hx j (e.first_active hw j)).symm⟩
  have hr : (firstMode (e.mat * Wᴴ)).rank = (doubled H).rank := by
    rw [← rank_self_mul_conjTranspose, hh, rank_self_mul_conjTranspose]
  have hv : closeThird (e.mat * Wᴴ) (flat 1) ≠ 0 := by
    rw [← he, double_dropRight]
    exact doubled_ne (by rw [partial_dropRight]; exact hu)
  have hm : closeMiddle (e.mat * Wᴴ) (flat 1) ≠ 0 := by
    rw [← he, double_dropMiddle]
    exact doubled_ne (by rw [partial_dropMiddle]; exact hu)
  have hl := e.first_product_bound hw x hm hv
  rwa [hr, ← he, double_dropRight, double_dropMiddle] at hl

end
end Holant.Residual
