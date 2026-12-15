import Holant.BlockLeg

/-!
# The two ranks of a positive block gate

Matrix rank counts private pairs. Rank across the two physical
wires counts ordered pairs of shared Schmidt indices. Both formulas
allow unused physical directions and an empty collection of sectors.
-/

open Matrix
open scoped ComplexOrder
noncomputable section
namespace Holant.PairData
open Classical BlockLeg

variable {A B : Type} [Fintype A] [Fintype B] (D : PairData A B)

theorem ordinary_rank :
    D.gate.rank = ∑ x, Fintype.card (D.d.U x) * Fintype.card (D.d.V x) := by
  obtain ⟨T,g⟩ := D.has_left_inverse
  have b : D.mat.rank = Fintype.card D.d.aux := by
    refine le_antisymm (rank_le_card_width _) ?_
    simpa only [g,rank_one] using rank_mul_le_right T D.mat
  rw [gate,rank_self_mul_conjTranspose,b,Fintype.card_sigma]
  simp only [Fintype.card_prod]

private theorem exchange {U V S T : Type} [Fintype U] [Fintype V] [Fintype S] [Fintype T]
    (f : U → V → S → T → ℂ) :
    (∑ u, ∑ v, ∑ i, ∑ j, f u v i j) = ∑ i, ∑ j, ∑ u, ∑ v, f u v i j := by
  have h : (∑ x : U × V, ∑ y : S × T, f x.1 x.2 y.1 y.2) =
      ∑ y : S × T, ∑ x : U × V, f x.1 x.2 y.1 y.2 := Finset.sum_comm
  simpa only [Fintype.sum_prod_type] using h

def armL := leg D.L (fun x i u => D.p x i * D.q x u)
def armR := leg D.R (fun x _ v => D.r x v)

theorem flattening : gateFlattening D.gate = D.armL * D.armRᵀ := by
  ext ⟨a,c⟩ ⟨b,d⟩
  rw [gateFlattening,of_apply,gate,mul_apply,Fintype.sum_sigma,mul_apply,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Fintype.sum_prod_type,conjTranspose_apply,mat_apply,star_sum,armL,armR,leg,
    of_apply,transpose_apply,Finset.sum_mul,Finset.mul_sum]
  rw [exchange,Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [star_mul]
  ring

theorem flattening_rank :
    (gateFlattening D.gate).rank = ∑ x, Fintype.card (D.d.S x) ^ 2 := by
  obtain ⟨L,hL⟩ := BlockLeg.left D.left_frame
    (w := fun x i u => D.p x i * D.q x u) D.d.u₀ (fun x i => mul_ne_zero (D.hp _ _) (D.hq _ _))
  obtain ⟨R,hR⟩ := BlockLeg.left D.right_frame
    (w := fun x _ v => D.r x v) D.d.v₀ (fun x _ => D.hr _ _)
  have s : L * gateFlattening D.gate * Rᵀ = 1 := by
    change L * D.armL = 1 at hL
    change R * D.armR = 1 at hR
    rw [D.flattening,← Matrix.mul_assoc,hL,Matrix.one_mul,← transpose_mul,hR,transpose_one]
  calc (gateFlattening D.gate).rank = Fintype.card (Rows D.d.S) := by
        apply le_antisymm
        · rw [D.flattening]
          exact (rank_mul_le_left _ _).trans (rank_le_card_width _)
        calc Fintype.card (Rows D.d.S) = (L * gateFlattening D.gate * Rᵀ).rank :=
                by rw [s,rank_one]
             _ ≤ _ := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
       _ = _ := by simp only [Rows,Fintype.card_sigma,Fintype.card_prod,pow_two]

theorem nonproduct_iff :
    ¬ Factors (A := A) (B := B) (R := ℂ) D.gate ↔
      1 < ∑ x, Fintype.card (D.d.S x) ^ 2 := by
  rw [← gate_rank,D.flattening_rank]

end Holant.PairData
