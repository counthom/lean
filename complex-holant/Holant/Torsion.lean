import Holant.Scalars
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.IsIntegral

/-!
# Uniform torsion for a bounded degree

Over the rationals use the cyclotomic polynomial. The assertion survives
finite extensions by the tower law and simple transcendental extensions
by descent of monic divisors of X^n - 1.
-/

open Polynomial IntermediateField
noncomputable section
namespace Holant.Words
open Classical

def BoundedRoots (F : Type) [Field F] [Algebra F ℂ] : Prop :=
  ∀ d : ℕ, ∃ m : ℕ, 0 < m ∧ ∀ z : ℂ, IsOfFinOrder z →
    (minpoly F z).natDegree ≤ d → z^m = 1

theorem bounded_totient (d : ℕ) : ∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, 0 < n → n.totient ≤ d → n ∣ m := by
  let S := (Finset.range (d+2)).erase 0
  have hp : 0 < ∏ i ∈ S, i := Finset.prod_pos fun i hi =>
    Nat.pos_of_ne_zero (Finset.mem_erase.mp hi).1
  refine ⟨_,Nat.mul_pos (Nat.factorial_pos d) hp,fun n hn hd => ?_⟩
  have hs : n.primeFactors ⊆ S := by
    intro p h
    obtain ⟨hp,hp',_⟩ := Nat.mem_primeFactors.mp h
    have hu := Nat.le_of_dvd (Nat.totient_pos.mpr hn) (Nat.totient_dvd_of_dvd hp')
    rw [Nat.totient_prime hp] at hu
    exact Finset.mem_erase.mpr ⟨hp.ne_zero,Finset.mem_range.mpr (by omega)⟩
  have hm := Nat.totient_mul_prod_primeFactors n
  exact dvd_trans (show n ∣ (n.totient * ∏ p ∈ n.primeFactors, p) by
      rw [hm]; exact dvd_mul_right _ _)
    (mul_dvd_mul (Nat.dvd_factorial (Nat.totient_pos.mpr hn) hd)
      (Finset.prod_dvd_prod_of_subset _ _ id hs))

theorem bounded_rat : BoundedRoots ℚ := by
  intro d
  obtain ⟨m,hm,hd⟩ := bounded_totient d
  refine ⟨m,hm,fun z hz he => ?_⟩
  have hn := orderOf_pos_iff.mpr hz
  have : NeZero (orderOf z) := ⟨hn.ne'⟩
  apply orderOf_dvd_iff_pow_eq_one.mp
  apply hd _ hn
  rw [← Polynomial.natDegree_cyclotomic _ ℚ,
    (IsPrimitiveRoot.orderOf z).minpoly_eq_cyclotomic_of_irreducible
      (Polynomial.cyclotomic.irreducible_rat hn)]
  exact he

variable {F : Type} [Field F] [Algebra F ℂ] {x : ℂ}

theorem finite_deg (E : IntermediateField F ℂ) [FiniteDimensional F E]
    {z : ℂ} (hz : z ∈ E) : (minpoly F z).natDegree ≤ Module.finrank F E := by
  rw [show z = E.val ⟨z,hz⟩ from rfl,minpoly.algHom_eq _ E.val.injective]
  exact minpoly.natDegree_le _

theorem tower_degree (E : IntermediateField F ℂ) [FiniteDimensional F E]
    {z : ℂ} (hz : IsIntegral E z) :
    (minpoly F z).natDegree ≤ Module.finrank F E * (minpoly E z).natDegree := by
  have := adjoin.finiteDimensional hz
  let L := E⟮z⟯
  have := Module.Finite.trans (R := F) (A := E) (M := L)
  rw [← adjoin.finrank hz,Module.finrank_mul_finrank]
  have : FiniteDimensional F (L.restrictScalars F) := this
  exact finite_deg (L.restrictScalars F) (mem_adjoin_simple_self E z)

theorem BoundedRoots.finite (h : BoundedRoots F) (E : IntermediateField F ℂ)
    [FiniteDimensional F E] : BoundedRoots E := by
  intro d
  obtain ⟨m,hm,he⟩ := h (Module.finrank F E * d)
  refine ⟨m,hm,fun z hz hd => he z hz ?_⟩
  have hi : IsIntegral E z := IsIntegral.of_pow (orderOf_pos_iff.mpr hz)
    (by rw [pow_orderOf_eq_one]; exact isIntegral_one)
  exact (tower_degree E hi).trans (Nat.mul_le_mul_left _ hd)

theorem descend_integral (hx : Transcendental F x) {b : F⟮x⟯} (hb : IsIntegral F b) :
    b ∈ Set.range (algebraMap F F⟮x⟯) := by
  obtain ⟨p,q,hpq⟩ := (mem_adjoin_simple_iff F (b:ℂ)).mp b.property
  by_cases hz : aeval x q = 0
  · exact ⟨0,Subtype.ext (by rw [hpq,hz,div_zero,map_zero]; rfl)⟩
  let B := F⟮(b:ℂ)⟯
  have he : IsIntegral F (b:ℂ) := hb.map (F⟮x⟯).val
  have : Algebra.IsAlgebraic F B := isAlgebraic_adjoin_simple he
  let c : B := ⟨b,mem_adjoin_simple_self _ _⟩
  have ht := (Algebra.IsAlgebraic.transcendental_iff F B).mp hx
  have hh : p.map (algebraMap F B) = C c * q.map (algebraMap F B) := by
    apply transcendental_iff_injective.mp ht
    rw [aeval_map_algebraMap,map_mul,aeval_C,aeval_map_algebraMap]
    exact ((eq_div_iff hz).mp hpq).symm
  have hc := congrArg (fun r : B[X] => r.coeff q.natDegree) hh
  simp only [coeff_map,coeff_C_mul,coeff_natDegree] at hc
  have hq : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr fun h => hz (by rw [h,map_zero])
  have hr : algebraMap F B (p.coeff q.natDegree / q.leadingCoeff) = c := by
    rw [map_div₀,hc,mul_div_cancel_right₀ _ ((map_ne_zero_iff _ (algebraMap F B).injective).mpr hq)]
  refine ⟨p.coeff q.natDegree / q.leadingCoeff,Subtype.ext ?_⟩
  exact congrArg (fun t : B => (t:ℂ)) hr

theorem BoundedRoots.transcendental (h : BoundedRoots F) (hx : Transcendental F x) :
    BoundedRoots F⟮x⟯ := by
  intro d
  obtain ⟨m,hm,he⟩ := h d
  refine ⟨m,hm,fun z hz hd => he z hz ?_⟩
  let E := F⟮x⟯
  have hn := orderOf_pos_iff.mpr hz
  have hi : IsIntegral E z := IsIntegral.of_pow hn
    (by rw [pow_orderOf_eq_one]; exact isIntegral_one)
  let p : F[X] := X ^ orderOf z - C 1
  have hp : p.Monic := monic_X_pow_sub_C _ hn.ne'
  have hv : minpoly E z ∣ p.map (algebraMap F E) := by
    apply minpoly.dvd
    rw [aeval_map_algebraMap]
    simp [p,pow_orderOf_eq_one]
  have hl : minpoly E z ∈ lifts (algebraMap F E) :=
    (lifts_iff_coeff_lifts _).mpr fun i => descend_integral hx
      (isIntegral_coeff_of_dvd p _ hp (minpoly.monic hi) hv i)
  obtain ⟨r,hr⟩ := (mem_lifts _).mp hl
  have hr' : r ≠ 0 := fun h => minpoly.ne_zero hi (by rw [← hr,h,Polynomial.map_zero])
  have hh : minpoly F z ∣ r := by
    apply minpoly.dvd
    rw [← aeval_map_algebraMap E,hr,minpoly.aeval]
  refine (natDegree_le_of_dvd hh hr').trans ?_
  rw [← hr,natDegree_map] at hd
  exact hd

theorem finite_generators (s : Finset ℂ) :
    ∃ K : Subfield ℂ, BoundedRoots K ∧ ∀ z ∈ s, z ∈ K := by
  induction s using Finset.induction_on with
  | empty =>
    have : FiniteDimensional ℚ ℚ⟮(0:ℂ)⟯ := adjoin.finiteDimensional isIntegral_zero
    exact ⟨(ℚ⟮(0:ℂ)⟯).toSubfield,bounded_rat.finite _,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨K,hK,hs⟩ := ih
    refine ⟨(K⟮x⟯).toSubfield,?_,fun z hz => ?_⟩
    · by_cases hi : IsIntegral K x
      · have := adjoin.finiteDimensional hi
        exact hK.finite (K⟮x⟯)
      · exact hK.transcendental (x := x) (fun h => hi (isAlgebraic_iff_isIntegral.mp h))
    · rcases Finset.mem_insert.mp hz with rfl|hz
      · exact mem_adjoin_simple_self _ _
      · exact (K⟮x⟯).algebraMap_mem ⟨z,hs z hz⟩

end Holant.Words
