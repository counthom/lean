import Holant.Peak
import Holant.OrbitCover

/-!
# Detecting an orbit value by polynomial moments

A pole of sufficiently large fixed order beats the number of points of a
net. The sum of translates then has strictly positive real part everywhere.
This avoids stationary phase and any coordinates on a quotient group.
-/

open Matrix
noncomputable section
namespace Holant.Replica
open Classical

variable {q h : GroupU → ℂ} {R : ℝ}

theorem exceeds_cover {D B C : ℝ} {p : ℕ} (hD : 0 < D) (hB : 0 < B) (hp : D < 2^p) :
    ∃ n : ℕ, D^n * C < (1/2 : ℝ) / (B/2^n + B/2^n)^p := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (2*C*(2*B)^p) ((one_lt_div hD).mpr hp)
  rw [div_pow,lt_div_iff₀ (by positivity),← pow_mul,mul_comm p n,pow_mul] at hn
  refine ⟨n,?_⟩
  rw [← add_div,← two_mul,div_pow,lt_div_iff₀ (by positivity),← mul_div_assoc,
    div_lt_iff₀ (by positivity)]
  linarith

theorem avg_translates {I : Type} [Fintype I] (c : I → GroupU) (hc : Continuous h) (hz : avg h = 0)
    (hp : ∀ g, 0 < ∑ i, (h ((c i)⁻¹ * g)).re) : False := by
  let f (i : I) (g : GroupU) := h ((c i)⁻¹ * g)
  have he (i) : Continuous (f i) := hc.comp (continuous_const.mul continuous_id)
  have hg (i) : avg (f i) = 0 := (avg_left h _).trans hz
  have hf : avg (fun g => ∑ i, f i g) = 0 := by
    rw [avg_sum f he]
    simp [hg]
  apply avg_nonzero (continuous_finsetSum _ fun i _ => he i) _ hf
  intro g
  rw [Complex.re_sum]
  exact hp g

/-- A polynomial size net estimate. The constant and the exponent do
not depend on the pole order. -/
def Cover (q : GroupU → ℂ) (R : ℝ) : Prop :=
  ∃ (D : ℕ) (B : ℝ), 0 < D ∧ 0 < B ∧
    ∀ n : ℕ, ∃ (I : Type) (_ : Fintype I) (c : I → GroupU),
      Fintype.card I = D^n ∧ ∀ g, ∃ i, R - (q ((c i)⁻¹ * g)).re ≤ B/2^n

theorem cover_of_dist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (f : GroupU → E) (hf : Continuous f)
    (he : ∀ g u, R - (q (u⁻¹*g)).re = ‖f g - f u‖^2 / 2) :
    Cover q R := by
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨D,r,hd,hr,hc⟩ := orbit_net f ⟨B,fun g => hB g (Set.mem_univ _)⟩
  refine ⟨D,r^2/2,hd,by positivity,fun n => ?_⟩
  obtain ⟨s⟩ := hc n
  refine ⟨s.indices,inferInstance,s.point,s.count,fun g => ?_⟩
  obtain ⟨i,hi⟩ := s.covers g
  refine ⟨i,?_⟩
  rw [he]
  have h₁ : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  calc
    _ ≤ (r/2^n)^2 / 2 := by gcongr
    _ = r^2/2 / (2^n)^2 := by rw [div_pow]; ring
    _ ≤ _ := by
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (2:ℝ)^n)
          |>.trans_eq (pow_two _).symm)

theorem Aligned.detect (ha : Aligned q h R) (hc : Cover q R)
    (hq : Continuous q) (hh : Continuous h) (hr : ∀ g, ‖q g‖ ≤ R) :
    ¬ NullMoments q h := by
  intro hn
  obtain ⟨D,B,hD,hB,hc⟩ := hc
  obtain ⟨p,hp⟩ := pow_unbounded_of_one_lt (D:ℝ) (by norm_num : (1:ℝ) < 2)
  obtain ⟨C,hC,hk⟩ := ha.bound hh hr p
  obtain ⟨n,ht⟩ := exceeds_cover (C := C) (by positivity) hB hp
  obtain ⟨I,_,c,hi,hx⟩ := hc n
  let s := B/(2:ℝ)^n
  have hs : 0 < s := by unfold s; positivity
  have hR : 0 ≤ R := (norm_nonneg _).trans (hr 1)
  have hz : R < ‖(↑(R+s) : ℂ)‖ := by rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]; linarith
  have hne (g) : (↑(R+s) : ℂ) - q g ≠ 0 :=
    sub_ne_zero.mpr fun h => (hr g).not_gt (h ▸ hz)
  have hcon : Continuous (kernel q h R s p) :=
    hh.div ((continuous_const.sub hq).pow p) (fun g => pow_ne_zero p (hne g))
  apply avg_translates c hcon (hn.peak hq hh hr hz p)
  intro g
  let F (i : I) := (kernel q h R s p ((c i)⁻¹ * g)).re
  have h₁ (i : I) : 0 < s + (R - (q ((c i)⁻¹ * g)).re) :=
    add_pos_of_pos_of_nonneg hs (sub_nonneg.mpr ((Complex.re_le_norm _).trans (hr _)))
  have h₂ (i : I) : 0 ≤ F i + C := le_trans
    (div_nonneg (by norm_num) (pow_nonneg (h₁ i).le p)) (hk s hs _)
  obtain ⟨i,hg⟩ := hx g
  have hh' : (D : ℝ)^n * C < ∑ j, (F j + C) := calc
    _ < (1/2 : ℝ)/(s+s)^p := ht
    _ ≤ (1/2 : ℝ)/(s+(R-(q ((c i)⁻¹ * g)).re))^p :=
      div_le_div_of_nonneg_left (by norm_num) (pow_pos (h₁ _) _)
        (pow_le_pow_left₀ (h₁ i).le (add_le_add_right hg _) _)
    _ ≤ F i + C := hk s hs _
    _ ≤ _ := Finset.single_le_sum (f := fun j => F j + C) (fun j _ => h₂ j)
      (Finset.mem_univ _)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,hi,nsmul_eq_mul,Nat.cast_pow] at hh'
  change 0 < ∑ j, F j
  linarith

end Holant.Replica
