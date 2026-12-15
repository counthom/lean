import Holant.Cyclic
import Holant.PolynomialMaps
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# Products and prime pieces in affine coordinates

Noetherianity gives a prime subset accounting for a given closure point.
The height of its ideal gives a finite measure for products of such sets.
-/

open MvPolynomial
noncomputable section
namespace Holant.Words
open Classical

variable {U V W I J K : Type} {c : U → I → ℂ} {d : V → J → ℂ} {e : W → K → ℂ}
  {S T : Set U} {D : Set V} {x : U}

def ideal (c : U → I → ℂ) (S : Set U) := vanishingIdeal ℂ (c '' S)

theorem mem_ideal {p : MvPolynomial I ℂ} :
    p ∈ ideal c S ↔ ∀ u ∈ S, eval (c u) p = 0 := by
  simp only [ideal,mem_vanishingIdeal_iff,aeval_eq_eval,Set.forall_mem_image]

theorem PrimeSet.prime (h : PrimeSet c S) : (ideal c S).IsPrime := by
  constructor
  · rw [ne_eq,Ideal.eq_top_iff_one,mem_ideal]
    obtain ⟨x,hx⟩ := h.1
    exact fun he => one_ne_zero ((map_one (eval (c x))).symm.trans (he x hx))
  intro p q hpq
  rw [mem_ideal,mem_ideal]
  exact h.2 p q fun x hx => by rw [← map_mul]; exact mem_ideal.mp hpq _ hx

theorem PrimeSet.test {f g : U → ℂ} (h : PrimeSet c S) (hf : PolyFn c f)
    (hg : PolyFn c g) (ht : ∀ u ∈ S, f u * g u = 0) :
    (∀ u ∈ S, f u = 0) ∨ ∀ u ∈ S, g u = 0 := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  simpa only [hp,hq] using h.2 p q (fun u hu => by rw [hp,hq]; exact ht _ hu)

theorem PrimeSet.image (h : PrimeSet c S) {F : U → V} (hf : Residual.PolynomialMap c d F) :
    PrimeSet d (F '' S) := by
  refine ⟨h.1.image _,fun p q hpq => ?_⟩
  simp only [Set.forall_mem_image] at hpq ⊢
  exact h.test (hf.pull p) (hf.pull q) hpq

theorem PrimeSet.product (h : PrimeSet c S) (g : PrimeSet d D) {F : U → V → W}
    (hl : ∀ v, Residual.PolynomialMap c e (fun u => F u v))
    (hr : ∀ u, Residual.PolynomialMap d e (F u)) : PrimeSet e (Set.image2 F S D) := by
  refine ⟨h.1.image2 g.1,fun p q hpq => ?_⟩
  simp only [Set.forall_mem_image2] at hpq ⊢
  by_cases hp : ∀ u ∈ S, ∀ v ∈ D, eval (e (F u v)) p = 0
  · exact Or.inl hp
  push Not at hp
  obtain ⟨x,hx,y,hy,hn⟩ := hp
  right
  intro u hu v hv
  have he (z) (hz : z ∈ S) : eval (e (F z y)) p * eval (e (F z v)) q = 0 := by
    rcases g.test ((hr z).pull p) ((hr z).pull q) (hpq z hz) with h₁|h₂
    · rw [h₁ y hy,zero_mul]
    rw [h₂ v hv,mul_zero]
  exact (h.test ((hl y).pull p) ((hl v).pull q) he).resolve_left (fun f => hn (f x hx)) u hu

theorem closure_union (h : x ∈ zClosure c (S ∪ T)) : x ∈ zClosure c S ∨ x ∈ zClosure c T := by
  by_contra! hn
  obtain ⟨hs,ht⟩ := hn
  simp only [zClosure,Set.mem_ofPred_eq] at hs ht
  push Not at hs ht
  obtain ⟨p,hp,hx⟩ := hs
  obtain ⟨q,hq,hy⟩ := ht
  exact (mul_ne_zero hx hy) (by rw [← map_mul]; exact h _ (fun y he => by
    rw [map_mul]; exact he.elim (fun hy => mul_eq_zero_of_left (hp _ hy) _)
      (fun hy => mul_eq_zero_of_right _ (hq _ hy))))

theorem ideal_anti (c : U → I → ℂ) (h : S ⊆ T) : ideal c T ≤ ideal c S :=
  fun _ hp => mem_ideal.mpr fun _ hy => mem_ideal.mp hp _ (h hy)

theorem prime_piece [Finite I] (h : x ∈ zClosure c S) :
    ∃ T ⊆ S, x ∈ zClosure c T ∧ PrimeSet c T := by
  let L : Set (Ideal (MvPolynomial I ℂ)) :=
    {p | ∃ T ⊆ S, x ∈ zClosure c T ∧ ideal c T = p}
  obtain ⟨_,⟨T,ht,hx,rfl⟩,hmax⟩ := wellFounded_gt.has_min L
    ⟨_,S,Set.Subset.rfl,h,rfl⟩
  have he (D : Set U) (hd : D ⊆ T) (hu : x ∈ zClosure c D) : ideal c D ≤ ideal c T :=
    le_of_eq ((ideal_anti c hd).eq_of_not_lt (fun hn => hmax _ ⟨D,hd.trans ht,hu,rfl⟩ hn)).symm
  refine ⟨T,ht,hx,?_,fun p q hq => ?_⟩
  · by_contra hn
    have e := hx 1 (fun t ht => (hn ⟨t,ht⟩).elim)
    exact one_ne_zero ((map_one _).symm.trans e)
  let A (p : MvPolynomial I ℂ) := {u ∈ T | eval (c u) p = 0}
  have hh (p) (hp : x ∈ zClosure c (A p)) : ∀ u ∈ T, eval (c u) p = 0 :=
    mem_ideal.mp (he (A p) (fun _ hu => hu.1) hp (mem_ideal.mpr fun _ hu => hu.2))
  have hs : T ⊆ A p ∪ A q := fun u hu =>
    (mul_eq_zero.mp (hq u hu)).imp (fun he => ⟨hu,he⟩) (fun he => ⟨hu,he⟩)
  exact (closure_union (zClosure_mono hs hx)).imp (hh _) (hh _)

def measure (c : U → I → ℂ) (S : Set U) := (ideal c S).height.toNat

theorem PrimeSet.stable [Finite I] (h : PrimeSet c S) (g : PrimeSet c T)
    (hs : S ⊆ T) (hm : measure c S ≤ measure c T) : T ⊆ zClosure c S := by
  have := h.prime
  have := g.prime
  have h₁ : (ideal c S).height ≠ ⊤ := Ideal.height_ne_top h.prime.ne_top
  have h₂ : (ideal c T).height ≠ ⊤ := Ideal.height_ne_top g.prime.ne_top
  have he : ideal c T = ideal c S := by
    by_contra hn
    have ht := Ideal.height_strict_mono_of_isPrime_of_isPrime ((ideal_anti c hs).lt_of_ne hn)
    apply ht.not_ge
    rw [← ENat.natCast_toNat h₁,← ENat.natCast_toNat h₂]
    exact_mod_cast hm
  intro t ht p hp
  exact mem_ideal.mp (he.symm ▸ (mem_ideal.mpr hp) : p ∈ ideal c T) t ht

end Holant.Words
