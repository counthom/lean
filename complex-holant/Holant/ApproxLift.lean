import Holant.ApproxExtend
import Holant.NearbyRoots

/-!
# Simultaneous real lifts over a relatively algebraically closed field
-/

open Filter Topology Polynomial
noncomputable section
namespace Holant.RealDescent
open Classical

variable {K E : Subfield ℝ} {a : Approx K E} {x : ℝ} {g : G}

def Closed (K : Subfield ℝ) : Prop :=
  ∀ (p : K[X]), p ≠ 0 → ∀ u, p.eval₂ K.subtype u = 0 → u ∈ K

theorem Good.rep (h : Good K x g) : ∃ f : ℕ → K,
    seq (fun i => (f i : ℝ)) = g ∧ Tendsto (fun i => (f i : ℝ)) atTop (𝓝 x) := by
  obtain ⟨f,rfl,ht,hk⟩ := h
  let v (i : ℕ) : K := if h : f i ∈ K then ⟨f i,h⟩ else 0
  have he : f =ᶠ[atTop] fun n => (v n : ℝ) := hk.mono fun n hn => by simp [v,hn]
  exact ⟨v,Germ.coe_eq.mpr he.symm,ht.congr' he⟩

def quotient : (ℕ → ℝ) →+* G where
  toFun := seq
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem Approx.polynomials (a : Approx K E) (p : E[X]) :
    ∃ q : ℕ → K[X], (∀ y : ℝ, Tendsto (fun n => (q n).eval₂ K.subtype y)
      atTop (𝓝 (aeval y p))) ∧
      ∀ r : ℕ → ℝ, seq (fun n => (q n).eval₂ K.subtype (r n)) = p.eval₂ a.f (seq r) := by
  choose v hv ht using fun i => (a.good (p.coeff i)).rep
  let s := Finset.range (p.natDegree+1)
  let q (n : ℕ) := ∑ i ∈ s, C (v i n) * X^i
  have he (n : ℕ) (u : ℝ) : (q n).eval₂ K.subtype u = ∑ i ∈ s, (v i n : ℝ) * u^i := by
    simp only [q,eval₂_finsetSum,eval₂_mul,eval₂_C,eval₂_X_pow]; rfl
  refine ⟨q,fun y => ?_,fun r => ?_⟩
  · simp only [he,aeval_def,eval₂_eq_sum_range]
    exact tendsto_finsetSum _ fun i _ => (ht i).mul_const _
  · simp only [he]
    let w (i : ℕ) (n : ℕ) := (v i n : ℝ) * (r n)^i
    have hh : (fun n => ∑ i ∈ s, (v i n : ℝ) * (r n)^i) = ∑ i ∈ s, w i := by
      funext n
      rw [Finset.sum_apply]
    rw [hh,eval₂_eq_sum_range]
    change quotient _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hv i]
    exact congrArg (seq (fun n => (v i n : ℝ)) * ·) (Germ.coe_pow r i)

theorem Approx.algebraic (a : Approx K E) (hc : Closed K) (hi : IsIntegral E x) :
    ∃ g, Lift a x g := by
  let p := minpoly E x
  have hp : aeval x p = 0 := minpoly.aeval _ _
  have hn := (minpoly.irreducible hi).separable.aeval_derivative_ne_zero hp
  have hd : HasDerivAt (fun y : ℝ => aeval y p) (aeval x (derivative p)) x := by
    simp only [aeval_def,eval₂_eq_eval_map,← derivative_map]
    exact Polynomial.hasDerivAt _ _
  obtain ⟨q,ht,he⟩ := a.polynomials p
  obtain ⟨r,hr,hq⟩ := nearby hd hn hp (fun n y => (q n).eval₂ K.subtype y)
    (fun n => (q n).continuous_eval₂ _) ht
  have hk : ∀ᶠ n in atTop, r n ∈ K := by
    filter_upwards [hq] with n hh
    exact hc (q n) (fun h => hh.2 (by simp [h]; rfl)) _ hh.1
  refine ⟨seq r,⟨r,rfl,hr,hk⟩,?_⟩
  change p.eval₂ a.f (seq r) = 0
  rw [← he r]
  exact Germ.coe_eq.mpr (hq.mono fun _ h => h.1)

theorem Approx.lift (a : Approx K E) (hc : Closed K) (x : ℝ) : ∃ g, Lift a x g := by
  by_cases hi : IsIntegral E x
  · exact a.algebraic hc hi
  obtain ⟨r,hr,ht⟩ := mem_closure_iff_seq_limit.mp (Rat.denseRange_cast x)
  refine ⟨seq r,⟨r,rfl,ht,Eventually.of_forall fun i => ?_⟩,by rw [minpoly.eq_zero hi,eval₂_zero]⟩
  obtain ⟨q,hq⟩ := hr i
  rw [← hq,← map_ratCast K.subtype q]
  exact (q : K).property

theorem approximations (hc : Closed K) (s : Finset ℝ) :
    ∃ E : Subfield ℝ, (∀ x ∈ s, x ∈ E) ∧ Nonempty (Approx K E) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨K,by simp,⟨start K⟩⟩
  | @insert x s _ ih =>
    obtain ⟨E,hs,⟨a⟩⟩ := ih
    obtain ⟨g,hg⟩ := a.lift hc x
    obtain ⟨B,hb,hx,he⟩ := hg.extend
    refine ⟨B,fun y hy => ?_,he⟩
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact hx
    · exact hb (hs _ hy)

end Holant.RealDescent
