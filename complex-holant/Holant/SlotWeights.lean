import Holant.VertexMinimum

/-! # A scalar variation counts the mass of each incident word -/

open Matrix
noncomputable section
namespace Holant.Layout
open Classical Replica Residual

variable {I A : Type} [Fintype I] [DecidableEq I] {W : I → Type}
    [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] {w : ∀ i, Bundle (W i)}

theorem axis_scalar (i : I) (z : ℂ) : axis (D := W) i (z • (1 : Sq (W i))) = z • 1 := by
  rw [axis_smul,axis_tensor,Function.update_eq_self,across_one]

theorem Packing.scalar (p : Packing w) (M : ArrayM) (d : I → ℂ)
    (h : ∀ i, localSum M (w i) = d i • 1) :
    localSum M p.slots = (∑ i, d i) • 1 := by
  have he := p.local_eq M
  simp_rw [h,axis_scalar,← Finset.sum_smul] at he
  ext a b
  obtain ⟨x,rfl⟩ := p.place.surjective a
  obtain ⟨y,rfl⟩ := p.place.surjective b
  simpa only [submatrix_apply,Matrix.smul_apply,one_apply,Equiv.apply_eq_iff_eq] using
    congrArg (fun T => T x y) he

variable [Fintype A]

def wordMass (u : A → ℂ) := ∑ j, ‖u j‖ ^ 2

theorem wordMass_pos {u : A → ℂ} (h : u ≠ 0) : 0 < wordMass u := by
  obtain ⟨i,e⟩ := Function.ne_iff.mp h
  exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_pos (norm_pos_iff.mpr e)⟩

theorem Packing.count_mass (p : Packing w) (M : ArrayM) (d : I → ℝ)
    (h : ∀ i, localSum M (w i) = (d i : ℂ) • 1) (u : p.ι → ℂ) :
    moment M (tab p.slots u) = ((∑ i, d i) * wordMass u : ℝ) := by
  rw [table_moment,p.scalar M _ h,smul_mulVec,one_mulVec,dotProduct_smul,
    smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_sum]
  simp [dotProduct,wordMass,Complex.conj_mul']

end Holant.Layout
