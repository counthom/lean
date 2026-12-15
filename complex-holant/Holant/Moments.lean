import Holant.Infinitesimal

/-!
# Marginal equations without a quantifier over unitaries
-/

open Matrix
noncomputable section
namespace Holant.Replica
open Classical

def moment (M : ArrayM) (t : Table) :=
  star t.val ⬝ᵥ (localSum M t.slots *ᵥ t.val)

def total (Γ : Menu) (M : ArrayM) := (Γ.map (moment M)).sum

variable {Γ : Menu}

theorem total_get (Γ : Menu) (M : ArrayM) :
    total Γ M = ∑ i : Fin Γ.length, moment M (Γ.get i) := by
  unfold total
  conv_lhs => arg 1; arg 2; rw [← List.ofFn_get Γ]
  rw [List.map_ofFn,List.sum_ofFn]
  rfl

theorem total_add (Γ : Menu) (M N : ArrayM) (c : ℂ) :
    total Γ (M + c • N) = total Γ M + c * total Γ N := by
  rw [total_get,total_get,total_get,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [moment,moment,moment,localSum_add,add_mulVec,smul_mulVec,dotProduct_add,
    dotProduct_smul,smul_eq_mul]

theorem localSum_vec {A : Type} [Fintype A] (a : Bundle A) (v : A → ℂ) (t : Angles) (i : A) :
    (localSum (localDiag t) a *ᵥ v) i = (angle t a i : ℂ) * v i := by
  rw [mulVec,dotProduct,Fintype.sum_eq_single i,localSum_diag,ite_eq_left rfl]
  exact fun j hj => by rw [localSum_diag,ite_eq_right hj.symm,zero_mul]

theorem total_diag (Γ : Menu) (u : GroupU) (t : Angles) :
    total Γ (rotate u (localDiag t)) = ((∑ i, mass Γ u i * theta Γ t i : ℝ) : ℂ) := by
  rw [total_get,Fintype.sum_sigma,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [moment,localSum_rotate,← mulVec_mulVec,← mulVec_mulVec,← rho_inv,← move_across,
    dotProduct,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.star_apply,localSum_vec,Complex.ofReal_mul,mul_left_comm,mul_comm]
  unfold theta mass
  simp only [tuple,WithLp.ofLp_toLp,drive,Complex.star_def,Complex.conj_mul',Complex.ofReal_pow]

theorem BalancedList.total_hermitian (hb : BalancedList Γ) (M : ArrayM)
    (hm : ∀ s, (M s).IsHermitian) : total Γ M = 0 := by
  obtain ⟨u,t,rfl⟩ := rotate_surj M hm
  rw [total_diag,hb,Complex.ofReal_zero]

theorem BalancedList.total_zero (hb : BalancedList Γ) (M : ArrayM) :
    total Γ M = 0 := by
  let H : ArrayM := fun s => (realPart (M s) : Sq s.ι)
  let K : ArrayM := fun s => (imaginaryPart (M s) : Sq s.ι)
  have he : H + Complex.I • K = M := funext fun s => realPart_add_I_smul_imaginaryPart _
  rw [← he,total_add,hb.total_hermitian H (fun s =>
    isHermitian_iff_isSelfAdjoint.mpr (realPart (M s)).property),
    hb.total_hermitian K (fun s => isHermitian_iff_isSelfAdjoint.mpr (imaginaryPart (M s)).property),
    mul_zero,add_zero]

theorem balanced_iff : BalancedList Γ ↔ ∀ M, total Γ M = 0 := by
  refine ⟨BalancedList.total_zero,fun h u t => ?_⟩
  apply Complex.ofReal_injective
  rw [← total_diag,h,Complex.ofReal_zero]

theorem total_changed (Γ : Menu) (v : Values Γ) (M : ArrayM) :
    total (changed Γ v) M = ∑ i : Fin Γ.length,
      star (v i) ⬝ᵥ (localSum M (Γ.get i).slots *ᵥ v i) := by
  rw [total,changed,List.map_ofFn,List.sum_ofFn]
  rfl

end Holant.Replica
