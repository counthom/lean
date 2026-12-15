import Holant.Hidden

/-!
# Removing hidden coordinates before specialization

An identity holding for all allowed moves with the same vector of
hidden coefficients gives an identity on the visible coordinates.
A single multiplier, nonzero on the prime piece, suffices. It may
vanish at the point of specialization.
-/

open MvPolynomial
noncomputable section
namespace Holant.Jets
open Classical Words

abbrev PairPoly (I : Type) := MvPolynomial (I ⊕ I) ℂ

variable {I L N : Type} {S : Set (I → ℂ)} {Q : Ideal (MvPolynomial I ℂ)}
  {F : N → (I → ℂ) → I → ℂ}

def Solution {R : Type} [CommRing R] [Algebra ℂ R] (Q : Ideal (MvPolynomial I ℂ)) (y : I → R) :=
  ∀ p ∈ Q, aeval y p = 0

def Regular (S : Set (I → ℂ)) (a : MvPolynomial I ℂ) := ∃ x ∈ S, eval x a ≠ 0

theorem Regular.mul (hs : PrimeSet id S) {a b : MvPolynomial I ℂ}
    (ha : Regular S a) (hb : Regular S b) : Regular S (a*b) := by
  obtain ⟨x,hx,he⟩ := ha
  obtain ⟨y,hy,hf⟩ := hb
  by_contra! h
  apply he
  have hz (t) (ht : t ∈ S) : eval t (a*b) = 0 := by
    by_contra hn
    exact h ⟨t,ht,hn⟩
  exact ((hs.2 a b fun t ht => by rw [← map_mul]; exact hz t ht).resolve_right
    (fun g => hf (g y hy))) x hx

def Fits (S : Set (I → ℂ)) (F : N → (I → ℂ) → I → ℂ) (Q : Ideal (MvPolynomial I ℂ))
    (p : PairPoly I) :=
  ∃ (a : MvPolynomial I ℂ) (r : PairPoly I), Regular S a ∧
    (∀ x ∈ S, ∀ n, eval (Sum.elim x (F n x)) r = 0) ∧
    ∀ {R : Type} [CommRing R] [Algebra ℂ R] (x y : I → R), Solution Q y →
      aeval (Sum.elim x y) r = aeval x a * aeval (Sum.elim x y) p

theorem eliminate (hs : PrimeSet id S) (hf : ∀ n, Residual.PolynomialMap id id (F n))
    (q : L → PairPoly I) (hq : ∀ i, ∀ {R : Type} [CommRing R] [Algebra ℂ R] (x y : I → R),
      Solution Q y → aeval (Sum.elim x y) (q i) = 0) (s : Finset L) (p : PairPoly I)
    (h : ∀ x ∈ S, ∃ b : L → ℂ, ∀ n, eval (Sum.elim x (F n x)) p =
      ∑ i ∈ s, b i * eval (Sum.elim x (F n x)) (q i)) : Fits S F Q p := by
  induction s using Finset.induction_on generalizing q p with
  | empty =>
    obtain ⟨x,hx⟩ := hs.1
    refine ⟨1,p,⟨x,hx,by simp⟩,fun y hy n => ?_,fun u v hv => by simp⟩
    obtain ⟨b,hb⟩ := h y hy
    simpa using hb n
  | @insert i s hi ih =>
    by_cases hz : ∀ x ∈ S, ∀ n, eval (Sum.elim x (F n x)) (q i) = 0
    · apply ih q hq
      intro x hx
      obtain ⟨b,hb⟩ := h x hx
      exact ⟨b,fun n => by simpa [Finset.sum_insert hi,hz x hx n] using hb n⟩
    push Not at hz
    obtain ⟨t,ht,m,hm⟩ := hz
    have hpair : Residual.PolynomialMap id id (fun x => Sum.elim x (F m x)) := by
      rintro (j|j)
      · exact PolyFn.var _ j
      · exact hf m j
    choose z hz using hpair.pull
    let rotate (f : PairPoly I) := rename Sum.inl (z (q i)) * f - rename Sum.inl (z f) * q i
    have step : ∀ x ∈ S, ∃ b : L → ℂ, ∀ n, eval (Sum.elim x (F n x)) (rotate p) =
        ∑ j ∈ s, b j * eval (Sum.elim x (F n x)) (rotate (q j)) := by
      intro x hx
      obtain ⟨b,hb⟩ := h x hx
      refine ⟨b,fun n => ?_⟩
      simp only [id_eq] at hz
      simp only [rotate,map_sub,map_mul,eval_rename,Function.comp_def,Sum.elim_inl,hz]
      rw [hb m,hb n,Finset.sum_insert hi,Finset.sum_insert hi]
      simp only [mul_add,add_mul,Finset.mul_sum,Finset.sum_mul,mul_sub,Finset.sum_sub_distrib]
      ring_nf
      try simp [mul_comm,mul_left_comm,mul_assoc]
    have hq' (j : L) {R : Type} [CommRing R] [Algebra ℂ R] (x y : I → R) (hy : Solution Q y) :
        aeval (Sum.elim x y) (rotate (q j)) = 0 := by
      simp only [rotate,map_sub,map_mul,hq i x y hy,hq j x y hy,mul_zero,sub_zero]
    obtain ⟨a,r,ha,hr,hg⟩ := ih (fun j => rotate (q j)) hq' (rotate p) step
    refine ⟨a*z (q i),r,Regular.mul hs ha ⟨t,ht,?_⟩,hr,?_⟩
    · simpa only [id_eq] using (hz (q i) t).trans_ne hm
    intro R _ _ x y hy
    rw [hg x y hy]
    simp only [rotate,map_sub,map_mul,hq i x y hy,aeval_rename,Function.comp_def,Sum.elim_inl,
      mul_zero,sub_zero,mul_assoc]

end Holant.Jets
