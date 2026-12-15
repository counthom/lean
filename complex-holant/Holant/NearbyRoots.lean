import Holant.Approximation
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Lifting a real simple root

For an approximating sequence of polynomials it suffices to have
pointwise convergence at each fixed real argument. Apply the intermediate
value theorem on intervals whose endpoints have opposite signs.
-/

open Filter Topology Polynomial
noncomputable section
namespace Holant.RealDescent
open Classical

theorem signs {p : ℝ → ℝ} {x d ε : ℝ} (hd : HasDerivAt p d x)
    (hne : d ≠ 0) (hx : p x = 0) (he : 0 < ε) :
    (∃ u ∈ Metric.ball x ε, p u < 0) ∧ (∃ v ∈ Metric.ball x ε, 0 < p v) := by
  constructor
  · by_contra! h
    apply hne
    refine IsLocalMin.hasDerivAt_eq_zero ?_ hd
    exact (eventually_mem_set.mpr (Metric.ball_mem_nhds x he)).mono fun u hu => hx.le.trans (h u hu)
  · by_contra! h
    apply hne
    refine IsLocalMax.hasDerivAt_eq_zero ?_ hd
    exact (eventually_mem_set.mpr (Metric.ball_mem_nhds x he)).mono fun u hu => (h u hu).trans hx.ge

theorem nearby {p : ℝ → ℝ} {x d : ℝ} (hd : HasDerivAt p d x)
    (hne : d ≠ 0) (hx : p x = 0) (q : ℕ → ℝ → ℝ)
    (hc : ∀ i, Continuous (q i)) (ht : ∀ y, Tendsto (fun n => q n y) atTop (𝓝 (p y))) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 x) ∧ ∀ᶠ n in atTop, q n (r n) = 0 ∧ q n ≠ 0 := by
  let Z (n : ℕ) := {y : ℝ | q n y = 0}
  have close (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ n in atTop, (∃ y ∈ Z n, dist y x < ε) ∧ q n ≠ 0 := by
    obtain ⟨⟨u,hu,hu'⟩,⟨v,hv,hv'⟩⟩ := signs hd hne hx he
    have ho : (Metric.ball x ε).OrdConnected := by rw [Real.ball_eq_Ioo]; infer_instance
    filter_upwards [(ht u).eventually (gt_mem_nhds hu'),(ht v).eventually (lt_mem_nhds hv')]
      with n h₁ h₂
    obtain ⟨y,hy,hy'⟩ := intermediate_value_uIcc ((hc n).continuousOn)
      (Set.mem_uIcc_of_le h₁.le h₂.le)
    exact ⟨⟨y,hy',ho.uIcc_subset hu hv hy⟩,fun hn => h₁.ne (congrFun hn u)⟩
  have pick (n : ℕ) : ∃ t : ℝ, (Z n).Nonempty →
      t ∈ Z n ∧ Metric.infDist x (Z n) = dist x t := by
    by_cases h : (Z n).Nonempty
    · obtain ⟨t,ht,he⟩ := (show IsClosed (Z n) from isClosed_eq (hc n) continuous_const
        ).exists_infDist_eq_dist h x
      exact ⟨t,fun _ => ⟨ht,he⟩⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose r hr using pick
  refine ⟨r,Metric.tendsto_nhds.mpr ?_,?_⟩
  · intro ε he
    filter_upwards [close ε he] with n hn
    obtain ⟨y,hy,hy'⟩ := hn.1
    rw [dist_comm,← (hr n ⟨y,hy⟩).2]
    exact (Metric.infDist_le_dist_of_mem hy).trans_lt ((dist_comm _ _).trans_lt hy')
  · filter_upwards [close 1 zero_lt_one] with n hn
    obtain ⟨y,hy,_⟩ := hn.1
    exact ⟨(hr n ⟨y,hy⟩).1,hn.2⟩

end Holant.RealDescent
