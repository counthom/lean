import Holant.InvertibleCone

/-!
# Irreducible families inside a diagram closure

Any irreducible family of closure points is covered by the closure of
one irreducible subset of the original set. Finitely many nonzero tests
on that subset can be imposed simultaneously without changing the closure.
-/

open MvPolynomial
noncomputable section
namespace Holant.Words
open Classical

variable {U I J : Type} {c : U → I → ℂ} {S T D : Set U}

theorem close_close (c : U → I → ℂ) (S : Set U) :
    zClosure c (zClosure c S) = zClosure c S := by
  apply Set.Subset.antisymm
  · intro x hx p hp
    exact hx p fun y hy => hy p hp
  exact fun _ hx => mem_zClosure hx

theorem PrimeSet.closed (h : PrimeSet c S) : PrimeSet c (zClosure c S) := by
  refine ⟨h.1.imp (fun _ hx => mem_zClosure hx),fun p q hpq => ?_⟩
  exact (h.2 p q fun x hx => hpq x (mem_zClosure hx)).imp
    (fun hp _ hx => hx p hp) (fun hq _ hx => hx q hq)

theorem PrimeSet.split (h : PrimeSet c S) (hs : S ⊆ zClosure c (T ∪ D)) :
    S ⊆ zClosure c T ∨ S ⊆ zClosure c D := by
  by_contra ht
  obtain ⟨ht,hd⟩ := not_or.mp ht
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp ht
  obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp hd
  simp only [zClosure,Set.mem_ofPred_eq] at hx' hy'
  push Not at hx' hy'
  obtain ⟨p,hp,hx'⟩ := hx'
  obtain ⟨q,hq,hy'⟩ := hy'
  have hpq (z) (hz : z ∈ S) : eval (c z) p * eval (c z) q = 0 := by
    rcases closure_union (hs hz) with h|h
    · exact mul_eq_zero_of_left (h p hp) _
    · exact mul_eq_zero_of_right _ (h q hq)
  exact (h.2 p q hpq).elim (fun hh => hx' (hh x hx)) (fun hh => hy' (hh y hy))

theorem PrimeSet.hull [Finite I] (h : PrimeSet c S) (hs : S ⊆ zClosure c T) :
    ∃ D ⊆ T, S ⊆ zClosure c D ∧ PrimeSet c D := by
  let L : Set (Ideal (MvPolynomial I ℂ)) :=
    {p | ∃ D ⊆ T, S ⊆ zClosure c D ∧ ideal c D = p}
  obtain ⟨_,⟨D,hd,he,rfl⟩,hmax⟩ := wellFounded_gt.has_min L
    ⟨_,T,Set.Subset.rfl,hs,rfl⟩
  have hf (W : Set U) (hw : W ⊆ D) (hu : S ⊆ zClosure c W) : ideal c W ≤ ideal c D :=
    le_of_eq ((ideal_anti c hw).eq_of_not_lt (fun hn => hmax _ ⟨W,hw.trans hd,hu,rfl⟩ hn)).symm
  refine ⟨D,hd,he,?_,fun p q hq => ?_⟩
  · obtain ⟨x,hx⟩ := h.1
    by_contra hn
    have e := he hx 1 (fun t ht => (hn ⟨t,ht⟩).elim)
    exact one_ne_zero ((map_one _).symm.trans e)
  let A (p : MvPolynomial I ℂ) := {u ∈ D | eval (c u) p = 0}
  have hh (p) (hp : S ⊆ zClosure c (A p)) : ∀ u ∈ D, eval (c u) p = 0 :=
    mem_ideal.mp (hf (A p) (fun _ hu => hu.1) hp (mem_ideal.mpr fun _ hu => hu.2))
  have hs : D ⊆ A p ∪ A q := fun u hu =>
    (mul_eq_zero.mp (hq u hu)).imp (fun he => ⟨hu,he⟩) (fun he => ⟨hu,he⟩)
  exact (h.split (he.trans (zClosure_mono hs))).imp (hh _) (hh _)

theorem PrimeSet.dense (h : PrimeSet c S) {f : U → ℂ} (hf : PolyFn c f)
    (hn : ∃ x ∈ S, f x ≠ 0) : zClosure c S ⊆ zClosure c {x ∈ S | f x ≠ 0} := by
  intro x hx p hp
  have he (y) (hy : y ∈ S) : f y * eval (c y) p = 0 := by
    by_cases hz : f y = 0
    · rw [hz,zero_mul]
    rw [hp y ⟨hy,hz⟩,mul_zero]
  obtain ⟨y,hy,hne⟩ := hn
  exact hx p ((h.test hf ⟨p,fun _ => rfl⟩ he).resolve_left (fun g => hne (g y hy)))

theorem PrimeSet.all_nonzero (h : PrimeSet c S) [Fintype J] {f : J → U → ℂ}
    (hf : ∀ i, PolyFn c (f i)) (hn : ∀ i, ∃ x ∈ S, f i x ≠ 0) :
    ∃ x ∈ S, ∀ i, f i x ≠ 0 := by
  have ht (s : Finset J) : ∃ x ∈ S, ∀ i ∈ s, f i x ≠ 0 := by
    induction s using Finset.induction_on with
    | empty => exact h.1.imp fun _ hx => ⟨hx,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨x,hx,hg⟩ := ih
      have hh := h.dense (hf i) (hn i) (mem_zClosure hx)
      choose p hp using hf
      let r := ∏ j ∈ s, p j
      have hr : eval (c x) r ≠ 0 := by
        simp only [r,map_prod,hp]
        exact Finset.prod_ne_zero_iff.mpr hg
      by_contra! hno
      apply hr
      apply hh
      rintro y ⟨hy,hne⟩
      obtain ⟨j,hj,hz⟩ := hno y hy
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact (hne hz).elim
      simp only [r,map_prod,hp]
      exact Finset.prod_eq_zero hj hz
  simpa using ht Finset.univ

theorem single_prime (c : U → I → ℂ) (x : U) : PrimeSet c {x} := by
  exact ⟨⟨x,rfl⟩,fun p q h => by simpa only [Set.forall_mem_singleton,mul_eq_zero] using h⟩

end Holant.Words
