import Holant.ConePassage

/-!
# A uniform bound on mutually separated rank charts

The determinant of a rectangular product factors through functions
from its small index set to its large one. Pairing two determinants
gives a dimension bound independent of the menu.
-/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica
variable {Γ Δ Ω : Menu} {k : Subfield ℂ}
    {A B I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {a : Bundle A} {b : Bundle B} {p q : Port}

namespace Overlap

def coeff (L : Matrix B A ℂ) (u : B → A) : ℂ :=
  ∑ σ : Equiv.Perm B, (↑↑(Equiv.Perm.sign σ) : ℂ) * ∏ j, L (σ j) (u j)

def term (T : Matrix A B ℂ) (u : B → A) : ℂ := ∏ j, T (u j) j

omit [DecidableEq A] in
theorem factor (L : Matrix B A ℂ) (T : Matrix A B ℂ) :
    (L * T).det = ∑ u, coeff L u * term T u := by
  simp only [det_apply',Matrix.mul_apply,coeff,term,Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ (α := B → A))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Fintype.prod_sum (fun j x => L (σ j) x * T x j),Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => by rw [Finset.prod_mul_distrib,mul_assoc]

end Overlap
end Holant.Tower
