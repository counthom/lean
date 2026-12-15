import Holant.PowerJets

/-!
# Lifting an idempotent through powers

Modulo the d-th power of the ideal of a special point, an approximate
idempotent D has a canonical corrected idempotent P. All polynomial
relations of the positive powers of D still hold at P, even in this
nonreduced ring. No choice or continuity of eigenvalues is needed.
-/

open Matrix Polynomial
noncomputable section
namespace Holant.Words
open Classical

variable {A R I : Type} [CommRing R] [Algebra ℂ R] {f : ℕ → R}

theorem PolynomialSeq.at_zero (h : PolynomialSeq f) (hz : ∀ n : ℕ, 0 < n → f n = 0) :
    f 0 = 0 := by
  obtain ⟨J,_,p,v,he⟩ := h
  by_contra hn
  obtain ⟨L,hl,_⟩ := Submodule.exists_le_ker_of_notMem
    (show f 0 ∉ (⊥ : Submodule ℂ R) from hn)
  let q := ∑ i, p i * C (L (v i))
  have hq (n : ℕ) : eval (n : ℂ) q = L (f n) := by
    rw [he]
    simp only [q,eval_finsetSum,eval_mul,eval_C,map_sum,map_smul,smul_eq_mul]
  have h₀ : q = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hi : Function.Injective (fun n : ℕ => ((n+1 : ℕ) : ℂ)) :=
      fun _ _ he => Nat.add_right_cancel (Nat.cast_injective he)
    refine (Set.infinite_range_of_injective hi).mono ?_
    rintro _ ⟨n,rfl⟩
    exact (hq _).trans (by rw [hz _ (Nat.succ_pos n),map_zero,eval_zero])
  apply hl
  change L (f 0) = 0
  rw [← hq,h₀,eval_zero]

theorem PolynomialSeq.sum [Fintype I] {v : ℕ → I → R}
    (h : ∀ i, PolynomialSeq (fun n => v n i)) : PolynomialSeq (fun n => ∑ i, v n i) := by
  suffices ∀ s : Finset I, PolynomialSeq (fun n => ∑ i ∈ s, v n i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

variable [Fintype A] [DecidableEq A]

namespace IdemLift

def fix (M : Matrix A A R) (d : ℕ) := 1 - (1 - M^d)^d

omit [Algebra ℂ R] in
theorem absorbs {M : Matrix A A R} {d : ℕ} (h : (M^2-M)^d = 0) :
    M^d * fix M d = M^d := by
  have he : M^d * (M-1)^d = 0 := by
    rw [← (Commute.sub_right (Commute.refl M) (Commute.one_right M)).mul_pow,
      Matrix.mul_sub,Matrix.mul_one,← sq,h]
  have hc : Commute (M-1) (∑ i ∈ Finset.range d, M^i) :=
    Commute.sum_right _ _ _ fun i _ =>
      ((Commute.refl M).sub_left (Commute.one_left M)).pow_right _
  have ht : M^d * (1-M^d)^d = 0 := by
    rw [← neg_sub,neg_pow',← geom_sum_mul M d,← hc.eq,hc.mul_pow]
    simp only [← Matrix.mul_assoc,he,Matrix.zero_mul]
  rw [fix,Matrix.mul_sub,Matrix.mul_one,ht,sub_zero]

omit [Algebra ℂ R] in
theorem correct {M : Matrix A A R} {d : ℕ} (h : (M^2-M)^d = 0) :
    IsIdempotentElem (fix M d) := by
  have he : M^d * (1-fix M d) = 0 := by
    rw [Matrix.mul_sub,Matrix.mul_one,absorbs h,sub_self]
  have hh (n : ℕ) : (1-M^d)^n * (1-fix M d) = 1-fix M d := by
    induction n with
    | zero => rw [pow_zero,Matrix.one_mul]
    | succ n ih => rw [pow_succ',Matrix.mul_assoc,ih,Matrix.sub_mul,Matrix.one_mul,he,sub_zero]
  have hz : fix M d * (1-fix M d) = 0 := by
    conv_lhs => lhs; unfold fix
    rw [Matrix.sub_mul,Matrix.one_mul,hh,sub_self]
  rw [Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at hz
  exact hz.symm

omit [Algebra ℂ R] in
theorem vanishes {M : Matrix A A R} {d : ℕ} (h : (M^2-M)^d = 0) :
    (M^d - fix M d)^d = 0 := by
  have hh : Commute (M^d) (fix M d) :=
    (Commute.one_right _).sub_right (((Commute.one_right _).sub_right (Commute.refl _)).pow_right d)
  have he : M^d - fix M d = (M^d - 1) * fix M d := by
    rw [Matrix.sub_mul,Matrix.one_mul,absorbs h]
  rw [he,(hh.sub_left (Commute.one_left _)).mul_pow]
  by_cases hd : d = 0
  · subst d
    simpa using h
  rw [(correct h).pow_eq hd,← neg_sub,neg_pow,Matrix.mul_assoc]
  have hz := (correct h).eq
  conv_lhs at hz => lhs; unfold fix
  rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_self] at hz
  rw [hz,Matrix.mul_zero]

omit [Algebra ℂ R] in
theorem unipotent {M : Matrix A A R} {d : ℕ} (h : (M^2-M)^d = 0) :
    (M^d - fix M d + 1 - 1)^d = 0 := by
  rw [add_sub_cancel_right]
  exact vanishes h

theorem poly {M : Matrix A A R} {d : ℕ} (h : (M^2-M)^d = 0) (i j : A) :
    PolynomialSeq (fun n : ℕ => ((M^d - fix M d + 1)^n * fix M d) i j) := by
  simp only [Matrix.mul_apply]
  exact PolynomialSeq.sum (v := fun n k => ((M^d - fix M d + 1)^n) i k * fix M d k j)
    fun k => (polynomial_powers (unipotent h) i k).mul (.const _)

omit [Algebra ℂ R] in
theorem value {M : Matrix A A R} {d : ℕ} (h : (M^2-M)^d = 0) (n : ℕ) :
    (M^d - fix M d + 1)^(n+1) * fix M d = M^(d*(n+1)) := by
  have he : (M^d - fix M d + 1)*fix M d = M^d := by
    rw [Matrix.add_mul,Matrix.one_mul,Matrix.sub_mul,absorbs h,(correct h).eq,sub_add_cancel]
  have hv : fix M d * M^d = M^d := by
    have hh : Commute (M^d) (fix M d) :=
      (Commute.one_right _).sub_right (((Commute.one_right _).sub_right (Commute.refl _)).pow_right d)
    exact hh.eq.symm.trans (absorbs h)
  rw [pow_mul]
  induction n with
  | zero => rw [Nat.zero_add,pow_one,pow_one,he]
  | succ n ih =>
    rw [pow_succ',Matrix.mul_assoc,ih,pow_succ' _ (n+1),pow_succ' _ n,← Matrix.mul_assoc,
      Matrix.add_mul,Matrix.sub_mul,hv,Matrix.one_mul,sub_add_cancel,Matrix.mul_assoc]

omit [Algebra ℂ R] in
theorem fixed {M : Matrix A A R} (h : IsIdempotentElem M) {d : ℕ} (hd : 0 < d) :
    fix M d = M := by
  rw [fix,h.pow_eq hd.ne',h.one_sub.pow_eq hd.ne',sub_sub_cancel]

end IdemLift
end Holant.Words
