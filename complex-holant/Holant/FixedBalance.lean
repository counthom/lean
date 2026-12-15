import Holant.FixedEndpoints

/-!
# Balance after choosing one word per vertex

Divide each chosen tensor by its Euclidean norm. The reweighting is
used for the balance argument only and does not change any return span.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Network
open Classical Replica Residual
variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k k' : Subfield ℂ} {Γ : Menu} {x y : Data R N} {t : Choice N} {c : Closed R N}

namespace Frozen

abbrev pin (t : Choice N) (i : X) : Node R where
  label := Tower.port Bundle.empty
  I := (N i).I
  edge := (N i).edge
  sign := (N i).sign
  sector _ := (N i).sector (t i)

def select (t : Choice N) (x : Data R N) : Data R (pin t) :=
  fun i => x ⟨i.1,t i.1⟩

def rescale (x : Data R N) (b : X → ℂ) : Data R N :=
  fun i => b i.1 • x i

def factor (y : Data R N) (t : Choice N) (i : X) : ℂ :=
  ((Real.sqrt (wordMass (y ⟨i,t i⟩)) : ℂ))⁻¹

def normalized (y : Data R N) (t : Choice N) := rescale (select t y) (factor y t)

theorem factor_norm (a : c.Admissible y t) (i : X) :
    star (factor y t i) * factor y t i = (wordMass (y ⟨i,t i⟩) : ℂ)⁻¹ := by
  have n := wordMass_pos ((row_active y i _).mp (a.2 i))
  rw [factor,star_inv₀,Complex.star_def,Complex.conj_ofReal,← mul_inv,← Complex.ofReal_mul,
    Real.mul_self_sqrt n.le]

theorem factor_ne (a : c.Admissible y t) (i : X) : factor y t i ≠ 0 :=
  inv_ne_zero (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (wordMass_pos ((row_active y i _).mp (a.2 i)))).ne')

theorem normalized_moment (a : c.Admissible y t) (M : ArrayM) (i : X) :
    moment M (tab (piece R N i (t i)).slots (normalized y t ⟨i,()⟩)) =
      ∑ j : (N i).I, ratio y t M ⟨i,j⟩ := by
  let p := piece R N i (t i)
  let v : p.ι → ℂ := y ⟨i,t i⟩
  let z := factor y t i
  have e : moment M (tab p.slots (z • v)) = (star z * z) * moment M (tab p.slots v) := by
    rw [table_moment,table_moment,star_smul,mulVec_smul,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,smul_eq_mul,mul_assoc]
  refine e.trans ?_
  rw [p.moment_eq,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    change (star (factor y t i) * factor y t i) * signal y M i (t i) j = _
    rw [factor_norm a,mul_comm,ratio,div_eq_mul_inv]

theorem balanced (h : Minimum k k' Γ R N x y) (f : Regular y) (a : c.Admissible y t) :
    BalancedList (catalogue (normalized y t)) := by
  apply balanced_iff.mpr
  intro M
  have e : ∑ z, ratio y t M z = 0 := by
    rw [← c.equiv.symm.sum_comp,Fintype.sum_prod_type]
    exact Finset.sum_eq_zero fun i _ => (Fintype.sum_bool _).trans (cancel h f a M i)
  rw [catalogue,named,total_listed,← e,Fintype.sum_sigma,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (∑ z : Unit, moment M (tab (piece R N i (t i)).slots (normalized y t ⟨i,z⟩))) = _
  rw [Fintype.sum_unique]
  exact normalized_moment a M i

end Frozen
end Holant.Layout.Network
