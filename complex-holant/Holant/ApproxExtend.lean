import Holant.Approximation

/-!
# Adjoining a real coordinate

Rational functions with nonzero denominator in the original field have
well-defined values in germs. Agreement on polynomial relations suffices.
-/

open Filter Topology Polynomial IntermediateField
noncomputable section
namespace Holant.RealDescent
open Classical

variable {K E : Subfield ℝ} {a : Approx K E} {x y z : ℝ} {g u v : G}

def Value (a : Approx K E) (x : ℝ) (g : G) (y : ℝ) (u : G) : Prop :=
  ∃ p q : E[X], aeval x q ≠ 0 ∧ y * aeval x q = aeval x p ∧
    u * q.eval₂ a.f g = p.eval₂ a.f g

theorem Value.const (a : Approx K E) (x : ℝ) (g : G) (r : E) :
    Value a x g r (a.f r) := by
  refine ⟨C r,1,by simp,?_,?_⟩
  · rw [map_one,mul_one,aeval_C]; rfl
  · simp

theorem Value.add (h : Value a x g y u) (k : Value a x g z v) :
    Value a x g (y+z) (u+v) := by
  obtain ⟨p,q,hq,hy,hu⟩ := h
  obtain ⟨r,s,hs,hz,hv⟩ := k
  refine ⟨p*s + r*q,q*s,by rw [map_mul]; exact mul_ne_zero hq hs,?_,?_⟩
  · simp only [map_add,map_mul,← hy,← hz]
    ring
  · simp only [eval₂_add,eval₂_mul,← hu,← hv]
    ring

theorem Value.mul (h : Value a x g y u) (k : Value a x g z v) :
    Value a x g (y*z) (u*v) := by
  obtain ⟨p,q,hq,hy,hu⟩ := h
  obtain ⟨r,s,hs,hz,hv⟩ := k
  refine ⟨p*r,q*s,by rw [map_mul]; exact mul_ne_zero hq hs,?_,?_⟩
  · rw [map_mul,map_mul,← hy,← hz,mul_mul_mul_comm]
  · rw [eval₂_mul,eval₂_mul,← hu,← hv,mul_mul_mul_comm]

theorem Value.good (l : Lift a x g) (h : Value a x g y u) : Good K y u := by
  obtain ⟨p,q,hq,hy,hu⟩ := h
  have he := (a.eval l.good p).mul ((a.eval l.good q).inv hq)
  rwa [← hy,← hu,mul_assoc,mul_inv_cancel₀ hq,mul_one,mul_assoc,
    (a.eval l.good q).cancel hq,mul_one] at he

theorem Value.unique (l : Lift a x g) (h : Value a x g y u)
    (k : Value a x g y v) : u = v := by
  obtain ⟨p,q,hq,hy,hu⟩ := h
  obtain ⟨r,s,hs,hz,hv⟩ := k
  have e := l.eq (p := p*s) (q := r*q) (by simp only [map_mul,← hy,← hz]; ring)
  rw [eval₂_mul,eval₂_mul,← hu,← hv,mul_assoc,mul_assoc,
    mul_comm (s.eval₂ a.f g) (q.eval₂ a.f g)] at e
  have hc := (a.eval l.good (q*s)).cancel (by rw [map_mul]; exact mul_ne_zero hq hs)
  rw [eval₂_mul] at hc
  replace e := congrArg (· * (q.eval₂ a.f g * s.eval₂ a.f g)⁻¹) e
  simpa only [mul_assoc u,mul_assoc v,hc,mul_one] using e

theorem Lift.value (l : Lift a x g) (y : E⟮x⟯) : ∃ u, Value a x g y u := by
  obtain ⟨p,q,h⟩ := (mem_adjoin_simple_iff E (y : ℝ)).mp y.property
  by_cases hq : aeval x q = 0
  · rw [h,hq,div_zero]
    exact ⟨_,Value.const a x g 0⟩
  exact ⟨_,p,q,hq,(eq_div_iff hq).mp h,show (q.eval₂ a.f g)⁻¹ * p.eval₂ a.f g *
    q.eval₂ a.f g = p.eval₂ a.f g from by
    rw [mul_comm _ (p.eval₂ a.f g),mul_assoc,mul_comm _ (q.eval₂ a.f g),
      (a.eval l.good q).cancel hq,mul_one]⟩

theorem Lift.extend (l : Lift a x g) :
    ∃ B : Subfield ℝ, E ≤ B ∧ x ∈ B ∧ Nonempty (Approx K B) := by
  let B := (E⟮x⟯).toSubfield
  have h : E ≤ B := fun y hy => (E⟮x⟯).algebraMap_mem (⟨y,hy⟩ : E)
  choose f hf using l.value
  let F : B →+* G := {
    toFun := f
    map_zero' := by
      exact (hf 0).unique l (by simpa using Value.const a x g 0)
    map_one' := by
      exact (hf 1).unique l (by simpa using Value.const a x g 1)
    map_add' := fun y z => (hf (y+z)).unique l ((hf y).add (hf z))
    map_mul' := fun y z => (hf (y*z)).unique l ((hf y).mul (hf z)) }
  refine ⟨B,h,mem_adjoin_simple_self E x,⟨a.le.trans h,F,fun y => (hf y).good l,?_⟩⟩
  intro y hy
  exact ((hf y).unique l (Value.const a x g ⟨y,a.le hy⟩)).trans (a.fix _ hy)

end Holant.RealDescent
