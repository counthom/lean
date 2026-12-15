import Holant.RankMinors

/-! # At rank r only the square of the number of r-element subsets is needed -/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica
variable {Γ Δ Ω : Menu} {k : Subfield ℂ}
    {A B I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {a : Bundle A} {b : Bundle B} {p q : Port}

namespace Overlap

theorem size [Fintype I] (L : I → Matrix B A ℂ) (T : I → Matrix A B ℂ)
    (e : ∀ i, L i * T i = 1)
    (h : ∀ i j, i ≠ j → (L i * T j * (L j * T i)).det = 0) :
    Fintype.card I ≤ (Nat.choose (Fintype.card A) (Fintype.card B)) ^ 2 := by
  obtain ⟨g,f⟩ := minor_factor (A := A) (B := B)
  let W := Columns A B × Columns A B
  let X : Matrix I W ℂ := of fun i p => coeff (L i) (pick p.1) * g (T i) p.2
  let Y : Matrix W I ℂ := of fun p j => g (T j) p.1 * coeff (L j) (pick p.2)
  have u : X * Y = 1 := by
    ext i j
    have d : (L i * T j * (L j * T i)).det = (1 : Sq I) i j := by
      by_cases w : i = j
      · subst j
        rw [e,Matrix.one_mul,det_one,Matrix.one_apply_eq]
      rw [h i j w,Matrix.one_apply_ne w]
    rw [← d,det_mul,f,f,mul_apply,Fintype.sum_prod_type,Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by simp only [X,Y,of_apply]; ring
  calc Fintype.card I = (X*Y).rank := by rw [u,rank_one]
       _ ≤ X.rank := rank_mul_le_left _ _
       _ ≤ Fintype.card W := rank_le_card_width _
       _ = _ := by simp only [W,Fintype.card_prod,Columns,Fintype.card_finset_len,pow_two]

end Overlap

end Holant.Tower
