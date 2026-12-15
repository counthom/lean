import Holant.GateRank

/-!
# Recovering the two Schmidt indices at one end of a block

For each sector and ordered pair of shared indices take one column.
A dual row can use just one nonzero entry on the private factor.
-/

open Matrix
noncomputable section
namespace Holant.BlockLeg
open Classical

variable {X A : Type} {S U : X → Type} [Fintype X] [∀ x, Fintype (S x)]
    [∀ x, Fintype (U x)] [Fintype A]

abbrev Rows (S : X → Type) := Σ x, S x × S x
abbrev Cols (S U : X → Type) := Σ x, S x × U x

def leg (E : Matrix A (Cols S U) ℂ) (w : ∀ x, S x → U x → ℂ) :
    Matrix (A × A) (Rows S) ℂ :=
  Matrix.of fun a i => ∑ u, (E a.1 ⟨i.1,i.2.1,u⟩ * w i.1 i.2.1 u) *
    star (E a.2 ⟨i.1,i.2.2,u⟩ * w i.1 i.2.2 u)

def sample (E : Matrix A (Cols S U) ℂ) (t : ∀ x, U x) :
    Matrix (Rows S) (A × A) ℂ :=
  Matrix.of fun i a => star (E a.1 ⟨i.1,i.2.1,t i.1⟩) * E a.2 ⟨i.1,i.2.2,t i.1⟩

omit [Fintype X] [∀ x, Fintype (S x)] [∀ x, Fintype (U x)] in
theorem inner {E : Matrix A (Cols S U) ℂ} (h : Frame E) (i j k l : Cols S U) (x y : ℂ) :
    (∑ a : A × A, star (E a.1 i) * E a.2 j *
      (E a.1 k * x * star (E a.2 l * y))) =
      (1 : Sq (Cols S U)) i k * (1 : Sq (Cols S U)) l j * (x * star y) := by
  rw [← h.eq,mul_apply,mul_apply,Fintype.sum_prod_type,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => by simp only [conjTranspose_apply,star_mul]; ring

omit [Fintype X] [∀ x, Fintype (S x)] in
theorem extract {E : Matrix A (Cols S U) ℂ} (h : Frame E) (w : ∀ x, S x → U x → ℂ)
    (t : ∀ x, U x) :
    sample E t * leg E w = diagonal (fun i : Rows S =>
      w i.1 i.2.1 (t i.1) * star (w i.1 i.2.2 (t i.1))) := by
  ext ⟨x,i,j⟩ ⟨y,k,l⟩
  simp only [mul_apply,sample,leg,of_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [inner h]
  by_cases a : x = y
  · subst y
    by_cases b : i = k <;> by_cases c : j = l <;>
      simp [one_apply,diagonal,b,c,Ne.symm]
  simp [one_apply,diagonal,a,Ne.symm]

theorem left {E : Matrix A (Cols S U) ℂ} (h : Frame E) {w : ∀ x, S x → U x → ℂ}
    (t : ∀ x, U x) (hw : ∀ x i, w x i (t x) ≠ 0) :
    ∃ T : Matrix (Rows S) (A × A) ℂ, T * leg E w = 1 := by
  let f (i : Rows S) := w i.1 i.2.1 (t i.1) * star (w i.1 i.2.2 (t i.1))
  have g (i : Rows S) : f i ≠ 0 := mul_ne_zero (hw _ _) (star_ne_zero.mpr (hw _ _))
  refine ⟨diagonal (fun i => (f i)⁻¹) * sample E t,?_⟩
  rw [Matrix.mul_assoc,extract h]
  change diagonal _ * diagonal f = _
  rw [diagonal_mul_diagonal]
  simp [g]

end Holant.BlockLeg
