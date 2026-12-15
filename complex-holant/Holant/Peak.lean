import Holant.Resolvent

/-!
# A positive lower bound for a complex peak

The first-order balance condition will make the imaginary part of the
coefficient little-o of its real deficit. For any fixed pole order,
the real part of the resolvent is then positive near the peak. A
uniform additive constant takes care of the rest of the compact group.
-/

open Matrix MeasureTheory
noncomputable section
namespace Holant.Replica
open Classical

variable {q h : GroupU → ℂ} {R : ℝ}

def Aligned (q h : GroupU → ℂ) (R : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ g, R - (q g).re < δ →
    |(q g).im| ≤ ε * (R - (q g).re) ∧ ‖h g - 1‖ ≤ ε

theorem near_peak (p : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (u : ℝ) (z : ℂ), |u| ≤ ε → ‖z-1‖ ≤ ε →
      1/2 ≤ (z / (1 - (u : ℂ) * Complex.I)^p).re := by
  let f (x : ℝ × ℂ) := (x.2 / (1 - (x.1 : ℂ) * Complex.I)^p).re
  have hc : ContinuousAt f (0,1) := by
    unfold f
    apply Complex.continuous_re.continuousAt.comp
    exact continuous_snd.continuousAt.div
      ((continuous_const.sub ((Complex.continuous_ofReal.comp continuous_fst).mul
        continuous_const)).pow _).continuousAt (by simp)
  obtain ⟨ε,hε,he⟩ := Metric.continuousAt_iff.mp hc (1/2) (by norm_num)
  refine ⟨ε/2,by positivity,fun u z hu hz => ?_⟩
  have ht := he (x := (u,z)) (by
    rw [Prod.dist_eq]
    simp only [Real.norm_eq_abs,dist_eq_norm,sub_zero]
    exact max_lt (by linarith) (by linarith))
  have hf : f (0,1) = 1 := by simp [f]
  rw [hf,Real.dist_eq,abs_lt] at ht
  change 1/2 ≤ f (u,z)
  linarith

theorem near_bound (p : ℕ) {u : ℝ} (hu : 0 < u) (z : ℂ) (t : ℝ)
    (he : 1/2 ≤ (z / (1 - ((t/u : ℝ) : ℂ) * Complex.I)^p).re) :
    (1/2 : ℝ) / u^p ≤ (z / ((u : ℂ) - (t : ℂ)*Complex.I)^p).re := by
  have h : (u : ℂ) - (t : ℂ) * Complex.I =
      (1 - ((t/u : ℝ) : ℂ) * Complex.I) * (u : ℂ) := by
    push_cast
    rw [sub_mul,one_mul,mul_right_comm _ Complex.I,div_mul_cancel₀ _ (by exact_mod_cast hu.ne')]
  rw [h,mul_pow,div_mul_eq_div_div,← Complex.ofReal_pow,Complex.div_ofReal_re]
  exact div_le_div_of_nonneg_right he (by positivity)

def kernel (q h : GroupU → ℂ) (R s : ℝ) (p : ℕ) (g : GroupU) : ℂ :=
  h g / (↑(R+s) - q g)^p

theorem Aligned.bound (ha : Aligned q h R) (hh : Continuous h) (hr : ∀ g, ‖q g‖ ≤ R)
    (p : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → ∀ g,
      (1/2 : ℝ) / (s + (R - (q g).re))^p ≤ (kernel q h R s p g).re + C := by
  obtain ⟨ε,hε,ht⟩ := near_peak p
  obtain ⟨δ,hδ,hd⟩ := ha ε hε
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hh.continuousOn
  have hb : 0 ≤ B := (norm_nonneg _).trans (hB 1 (Set.mem_univ _))
  refine ⟨(B+1)/δ^p,by positivity,?_⟩
  intro s hs g
  have hD : 0 ≤ R - (q g).re := sub_nonneg.mpr ((Complex.re_le_norm _).trans (hr g))
  let u := s + (R - (q g).re)
  have hu : 0 < u := add_pos_of_pos_of_nonneg hs hD
  have he : (↑(R+s) : ℂ) - q g = ↑u - ↑(q g).im * Complex.I := by
    apply Complex.ext <;> simp [u]; ring
  by_cases hdg : R - (q g).re < δ
  · have hh' := hd g hdg
    have hc := ht ((q g).im/u) _ (by
      rw [abs_div,abs_of_pos hu,div_le_iff₀ hu]
      exact hh'.1.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hs.le) hε.le)) hh'.2
    rw [kernel,he]
    exact (near_bound p hu _ _ hc).trans (le_add_of_nonneg_right (by positivity))
  · have hlu : δ ≤ u := (not_lt.mp hdg).trans (le_add_of_nonneg_left hs.le)
    have ht' : δ ≤ ‖(↑(R+s) : ℂ) - q g‖ :=
      hlu.trans (by apply le_trans _ (Complex.re_le_norm _); simp [u]; linarith)
    have hn : ‖kernel q h R s p g‖ ≤ B/δ^p := by
      rw [kernel,norm_div,norm_pow]
      exact div_le_div₀ hb (hB g (Set.mem_univ _)) (by positivity) (pow_le_pow_left₀ hδ.le ht' p)
    have h₀ := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hn)
    have h₁ : (1/2:ℝ) / u^p ≤ 1 / δ^p :=
      div_le_div₀ (by norm_num) (by norm_num) (by positivity) (pow_le_pow_left₀ hδ.le hlu p)
    rw [add_div]
    exact h₁.trans (by linarith)

end Holant.Replica
