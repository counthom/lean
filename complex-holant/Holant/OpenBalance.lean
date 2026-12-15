import Holant.OpenLimit

/-! # Balance of the single product with all selected slots open -/

open Matrix
noncomputable section
namespace Holant.Layout.Network
open Classical Replica Residual
variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k k' : Subfield ℂ} {Γ : Menu} {x y : Data R N} {t : Choice N} {c : Closed R N}

namespace Frozen
open OpenProduct Strand

abbrev washed (y : Data R N) (t : Choice N) := rescale y (factor y t)

theorem washed_unit (a : c.Admissible y t) (i : X) :
    star (washed y t ⟨i,t i⟩) ⬝ᵥ washed y t ⟨i,t i⟩ = 1 := by
  let v := y ⟨i,t i⟩
  have e : star v ⬝ᵥ v = (wordMass v : ℂ) := by
    simp [dotProduct,wordMass,Complex.conj_mul']
  change star (factor y t i • v) ⬝ᵥ (factor y t i • v) = 1
  rw [star_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,
    factor_norm a,e]
  exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (wordMass_pos
    ((row_active y i _).mp (a.2 i))).ne')

theorem washed_row (a : c.Admissible y t) (i : X) :
    star (row R N (washed y t) i (t i)) ⬝ᵥ row R N (washed y t) i (t i) = 1 :=
  (OpenProduct.reindex (piece R N i (t i)).place
    (washed y t ⟨i,t i⟩) (washed y t ⟨i,t i⟩)).trans (washed_unit a i)

theorem merge_balanced (h : Minimum k k' Γ R N x y) (f : Regular y) (a : c.Admissible y t) :
    BalancedList (catalogue (merge t (washed y t))) := by
  apply balanced_iff.mpr
  intro M
  have g := balanced_iff.mp (balanced h f a) M
  rw [catalogue,named,total_listed,Fintype.sum_sigma] at g
  rw [catalogue,named,total_listed,Fintype.sum_sigma,Fintype.sum_unique]
  change (∑ _ : Unit, moment M (tab (grouping t).slots
    (tensor (fun i => washed y t ⟨i,t i⟩) ∘ (grouping t).place.symm))) = 0
  rw [Fintype.sum_unique]
  refine (pack_moment (grouping t) (fun i => washed y t ⟨i,t i⟩) (washed_unit a) M).trans ?_
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) g
  change _ = ∑ r : Unit, moment M (tab (piece R N i (t i)).slots (normalized y t ⟨i,r⟩))
  rw [Fintype.sum_unique]
  rfl

end Frozen
end Holant.Layout.Network
