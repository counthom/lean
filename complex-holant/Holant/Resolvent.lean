import Holant.OrbitAverage

/-!
# Resolvents from polynomial moments

If all polynomial moments against a function vanish, the moments
continue to vanish after division by z minus the coordinate, whenever
z is outside the containing disk. Iterating gives the peak kernels.
-/

open Matrix MeasureTheory
noncomputable section
namespace Holant.Replica
open Classical

variable {q h : GroupU → ℂ} {R : ℝ} {z : ℂ}

def NullMoments (q h : GroupU → ℂ) : Prop :=
  ∀ n : ℕ, avg (fun g => h g * q g ^ n) = 0

theorem avg_sub {f h : GroupU → ℂ} (hf : Continuous f) (hh : Continuous h) :
    avg (fun g => f g - h g) = avg f - avg h :=
  integral_sub (integrable hf) (integrable hh)

theorem avg_nonzero (hh : Continuous h) (hp : ∀ g, 0 < (h g).re) : avg h ≠ 0 := by
  intro he
  have ht := integral_pos_of_integrable_nonneg_nonzero (μ := Measure.haar)
    (Complex.continuous_re.comp hh) (integrable hh).re
    (fun g => (hp g).le) (x := 1) (hp 1).ne'
  change 0 < ∫ g, RCLike.re (h g) ∂Measure.haar at ht
  rw [integral_re (integrable hh)] at ht
  change 0 < (avg h).re at ht
  simp [he] at ht

theorem growth_zero (hh : Continuous h) (hr : ∀ g, ‖q g‖ ≤ R) (hz : R < ‖z‖)
    (he : ∀ n : ℕ, avg (fun g => h g * q g ^ n) = z ^ n * avg h) : avg h = 0 := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hh.continuousOn
  have hC' : 0 ≤ C := (norm_nonneg _).trans (hC 1 (Set.mem_univ _))
  have hr' : 0 ≤ R := (norm_nonneg _).trans (hr 1)
  have hz' : 0 < ‖z‖ := lt_of_le_of_lt hr' hz
  let m := (Measure.haar (G := GroupU)).real Set.univ
  have hb (n : ℕ) : ‖avg h‖ ≤ C * m * (R / ‖z‖)^n := by
    have hu : ‖avg (fun g => h g * q g ^ n)‖ ≤ (C * R ^ n) * m := by
      apply norm_integral_le_of_norm_le_const
      apply Filter.Eventually.of_forall
      intro g
      rw [norm_mul,norm_pow]
      exact mul_le_mul (hC g (Set.mem_univ _)) (pow_le_pow_left₀ (norm_nonneg _) (hr g) n)
        (by positivity) hC'
    rw [he,norm_mul,norm_pow,mul_comm (‖z‖^n)] at hu
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact hu.trans_eq (by ring)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr' hz'.le)
    ((div_lt_one hz').mpr hz)).const_mul (C*m)
  have hw := ge_of_tendsto' ht hb
  rw [mul_zero] at hw
  exact norm_le_zero_iff.mp hw

theorem NullMoments.divide (hn : NullMoments q h) (hq : Continuous q) (hh : Continuous h)
    (hr : ∀ g, ‖q g‖ ≤ R) (hz : R < ‖z‖) :
    NullMoments q (fun g => h g / (z-q g)) := by
  let b := fun g => h g / (z-q g)
  have hne (g) : z - q g ≠ 0 :=
    sub_ne_zero.mpr fun h => (hr g).not_gt (h ▸ hz)
  have hb : Continuous b := hh.div (continuous_const.sub hq) hne
  have he (n : ℕ) : avg (fun g => b g * q g ^ (n+1)) = z * avg (fun g => b g * q g ^ n) := by
    have hu : (fun g => b g * q g ^ (n+1)) =
        fun g => z * (b g * q g ^ n) - h g * q g ^ n := by
      funext g
      unfold b
      field_simp [hne]
      ring
    rw [hu,avg_sub (f := fun g => z * (b g * q g ^ n)) (h := fun g => h g * q g ^ n)
      (continuous_const.mul (hb.mul (hq.pow n))) (hh.mul (hq.pow n)),
      avg_mul,hn n,sub_zero]
  have hw (n : ℕ) : avg (fun g => b g * q g ^ n) = z ^ n * avg b := by
    induction n with
    | zero => simp
    | succ n ih => rw [he,ih,pow_succ',mul_assoc]
  intro n
  exact (hw n).trans (by rw [growth_zero hb hr hz hw,mul_zero])

theorem NullMoments.peak (hn : NullMoments q h) (hq : Continuous q) (hh : Continuous h)
    (hr : ∀ g, ‖q g‖ ≤ R) (hz : R < ‖z‖) (p : ℕ) :
    avg (fun g => h g / (z-q g)^p) = 0 := by
  have hne (g) : z - q g ≠ 0 :=
    sub_ne_zero.mpr fun h => (hr g).not_gt (h ▸ hz)
  have h₁ (n : ℕ) : NullMoments q (fun g => h g / (z-q g)^n) := by
    induction n with
    | zero => simpa
    | succ n ih =>
      simpa only [pow_succ,div_div] using
        ih.divide hq (hh.div ((continuous_const.sub hq).pow n) fun g => pow_ne_zero _ (hne g)) hr hz
  simpa only [pow_zero,mul_one] using h₁ p 0

end Holant.Replica
