import Holant.Phases

/-!
# From signed balance to the adjoint of every named tensor

A scalar sine estimate controls the imaginary part by the real deficit.
Unlike a Taylor expansion with a uniform remainder in the group variable,
it is relative to the displacement of the tuple itself.
-/
open Matrix Filter Topology
noncomputable section
namespace Holant.Replica
open Classical

theorem sine_error_pos {x : ℝ} (h : 0 ≤ x) (ht : x < Real.pi / 2) :
    |Real.sin x - x| ≤ x * (1 - Real.cos x) := by
  have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],ht⟩
  have he := Real.le_tan h ht
  rw [Real.tan_eq_sin_div_cos,le_div_iff₀ hc] at he
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.sin_le h))]
  linarith

theorem sine_error {x ε : ℝ} (h : |x| < min ε (Real.pi / 2)) :
    |Real.sin x - x| ≤ ε * (1 - Real.cos x) := by
  have he := sine_error_pos (abs_nonneg x) (lt_min_iff.mp h).2
  rw [Real.cos_abs] at he
  have h₁ := he.trans (mul_le_mul_of_nonneg_right (lt_min_iff.mp h).1.le
    (sub_nonneg.mpr (Real.cos_le_one x)))
  rcases le_total 0 x with hx|hx
  · rwa [abs_of_nonneg hx] at h₁
  · rw [abs_of_nonpos hx,Real.sin_neg,neg_sub_neg,abs_sub_comm] at h₁
    exact h₁

theorem balanced_angles {I : Type} [Fintype I] (w t : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (h : ∑ i, w i * t i = 0)
    {ε : ℝ} (ht : ∀ i, |t i| < min ε (Real.pi / 2)) :
    |(∑ i, (w i : ℂ) * star (phase (t i))).im| ≤
      ε * ((∑ i, w i) - (∑ i, (w i : ℂ) * star (phase (t i))).re) := by
  simp only [Complex.re_sum,Complex.im_sum,Complex.re_ofReal_mul,Complex.im_ofReal_mul,
    Complex.star_def,Complex.conj_re,Complex.conj_im,phase,Complex.exp_ofReal_mul_I_im,
    Complex.exp_ofReal_mul_I_re,mul_neg,Finset.sum_neg_distrib,abs_neg]
  conv_lhs => arg 1; rw [← sub_zero (∑ i, w i * Real.sin (t i)),← h]
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg (hw i)]
  exact (mul_le_mul_of_nonneg_left (sine_error (ht i)) (hw i)).trans_eq (by ring)

variable {Γ : Menu}

theorem BalancedList.narrow (h : BalancedList Γ) : Narrow Γ := by
  intro ε hε
  filter_upwards [rebuild_list Γ (lt_min hε Real.pi_div_two_pos)] with g hg
  rw [deficit,← hg.1,rebuilt,rotation_overlap,← mass_sum Γ (axis g)⁻¹]
  exact balanced_angles _ _ (fun _ => sq_nonneg _) (h _ _) hg.2

theorem BalancedList.named (h : BalancedList Γ) (k : Subfield ℂ) (t : Table) (ht : t ∈ Γ) :
    (fun i => star (t.val i)) ∈ Space k Γ t.slots.dual :=
  h.narrow.named k t ht

end Holant.Replica
