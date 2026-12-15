import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A finite covering estimate

Iterate a single finite cover of the unit ball by quarter balls.
Centers are chosen in the image so that they can act by translations
on the group. No volume formula for orbits is required.
-/

noncomputable section
namespace Holant.Replica
open Classical Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {G : Type*} [Nonempty G]

structure Net (f : G → E) (r : ℝ) (N : ℕ) where
  indices : Type
  [finite : Fintype indices]
  point : indices → G
  count : Fintype.card indices = N
  covers : ∀ g, ∃ i, ‖f g - f (point i)‖ ≤ r

attribute [instance] Net.finite

theorem halving (f : G → E) :
    ∃ (I : Type) (_ : Fintype I), 0 < Fintype.card I ∧
      ∀ (y : E) (r : ℝ), 0 < r → ∃ p : I → G, ∀ g, ‖f g - y‖ ≤ r →
        ∃ i, ‖f g - f (p i)‖ ≤ r/2 := by
  obtain ⟨S,_,hs,hc⟩ := (isCompact_closedBall (0 : E) 1).finite_cover_balls
    (e := 1/4) (by norm_num)
  let : Fintype S := hs.fintype
  have hh (x : E) (h : ‖x‖ ≤ 1) : ∃ i : S, ‖x - i.val‖ < 1 / 4 := by
    obtain ⟨v,hv⟩ := Set.mem_iUnion.mp (hc (show x ∈ closedBall (0:E) 1 by simpa using h))
    obtain ⟨hi,hb⟩ := Set.mem_iUnion.mp hv
    exact ⟨⟨v,hi⟩,by simpa [mem_ball,dist_eq_norm] using hb⟩
  let e := Fintype.equivFin S
  have : Nonempty S := ⟨(hh 0 (by simp)).choose⟩
  refine ⟨Fin (Fintype.card S),inferInstance,Fintype.card_pos,?_⟩
  intro y r hr
  let t (i : S) := y + r • i.val
  have h₁ (g : G) (hg : ‖f g - y‖ ≤ r) : ∃ i : S, ‖f g - t i‖ < r / 4 := by
    obtain ⟨i,hi⟩ := hh (r⁻¹ • (f g - y)) (by
      rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hr,mul_one]
      exact hg)
    have h := mul_lt_mul_of_pos_left hi hr
    rw [← Real.norm_of_nonneg hr.le,← norm_smul,Real.norm_of_nonneg hr.le,smul_sub,smul_inv_smul₀ hr.ne',
      sub_sub] at h
    exact ⟨i,h.trans_eq (by ring)⟩
  have h₂ (i : S) : ∃ a : G, ∀ g, ‖f g - t i‖ < r/4 → ‖f g - f a‖ ≤ r/2 := by
    by_cases h : ∃ a, ‖f a - t i‖ < r/4
    · obtain ⟨a,ha⟩ := h
      refine ⟨a,fun g hg => ?_⟩
      have h := norm_sub_le_norm_sub_add_norm_sub (f g) (t i) (f a)
      rw [norm_sub_rev (t i)] at h
      linarith
    · exact ⟨Classical.arbitrary _,fun g hg => (h ⟨g,hg⟩).elim⟩
  choose p hp using h₂
  refine ⟨p ∘ e.symm,fun g hg => ?_⟩
  obtain ⟨i,hi⟩ := h₁ g hg
  exact ⟨e i,by simpa using hp i g hi⟩

theorem orbit_net (f : G → E) (hb : ∃ R, ∀ g, ‖f g‖ ≤ R) :
    ∃ (D : ℕ) (R : ℝ), 0 < D ∧ 0 < R ∧
      ∀ n : ℕ, Nonempty (Net f (R / 2^n) (D^n)) := by
  obtain ⟨B,hB⟩ := hb
  obtain ⟨I,_,hi,step⟩ := halving f
  let D := Fintype.card I
  let R := 2 * |B| + 1
  have hr : 0 < R := by unfold R; positivity
  refine ⟨D,R,hi,hr,?_⟩
  intro n
  induction n with
  | zero =>
    let g₀ := Classical.arbitrary G
    refine ⟨⟨Unit,fun _ => g₀,by simp,fun g => ⟨(),?_⟩⟩⟩
    simp only [pow_zero,div_one,R]
    linarith [norm_sub_le (f g) (f g₀),hB g,hB g₀,le_abs_self B]
  | succ n ih =>
    obtain ⟨s⟩ := ih
    choose p hp using fun j => step (f (s.point j)) (R/2^n) (by positivity)
    refine ⟨⟨s.indices × I,fun t => p t.1 t.2,?_,?_⟩⟩
    · rw [Fintype.card_prod,s.count,pow_succ]
    · intro g
      obtain ⟨i,hi⟩ := s.covers g
      obtain ⟨j,hj⟩ := hp i g hi
      exact ⟨(i,j),by rw [pow_succ,div_mul_eq_div_div]; exact hj⟩

end Holant.Replica
