import Holant.Newton
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Interpolation in a possibly nonreduced complex algebra

A matrix congruent to identity modulo a nilpotent ideal has polynomial
powers. Applying a scalar linear functional proves interpolation even in
the presence of zero divisors.
-/

open Matrix Polynomial
noncomputable section
namespace Holant.Words
open Classical

variable {A R I : Type} [CommRing R] [Algebra ℂ R] {f g : ℕ → R}

def PolynomialSeq (f : ℕ → R) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (p : I → ℂ[X]) (v : I → R),
    ∀ n : ℕ, f n = ∑ i, (p i).eval (n : ℂ) • v i

theorem PolynomialSeq.const (a : R) : PolynomialSeq (fun _ => a) :=
  ⟨Unit,inferInstance,fun _ => 1,fun _ => a,fun _ => by simp⟩

theorem PolynomialSeq.add (h : PolynomialSeq f) (g' : PolynomialSeq g) :
    PolynomialSeq (fun n => f n + g n) := by
  obtain ⟨I,_,p,u,hp⟩ := h
  obtain ⟨J,_,q,v,hq⟩ := g'
  exact ⟨I ⊕ J,inferInstance,Sum.elim p q,Sum.elim u v,fun n => by
    simp [Fintype.sum_sum_type,hp,hq]⟩

theorem PolynomialSeq.mul (h : PolynomialSeq f) (g' : PolynomialSeq g) :
    PolynomialSeq (fun n => f n * g n) := by
  obtain ⟨I,_,p,u,hp⟩ := h
  obtain ⟨J,_,q,v,hq⟩ := g'
  refine ⟨I × J,inferInstance,fun i => p i.1 * q i.2,fun i => u i.1 * v i.2,fun n => ?_⟩
  dsimp only
  rw [hp,hq,Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [eval_mul,mul_smul,smul_mul_assoc,mul_smul_comm]

theorem PolynomialSeq.test {x : ℕ → I → R} (h : ∀ i, PolynomialSeq (fun n => x n i))
    (p : MvPolynomial I ℂ) :
    PolynomialSeq (fun n => MvPolynomial.aeval (x n) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C]; exact .const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul,MvPolynomial.aeval_X]; exact hp.mul (h i)

theorem PolynomialSeq.vanish (h : PolynomialSeq f) {m : ℕ} (hm : 0 < m)
    (hz : ∀ n, f (m*n) = 0) : f 1 = 0 := by
  obtain ⟨I,_,p,v,he⟩ := h
  by_contra hn
  obtain ⟨L,hl,_⟩ := Submodule.exists_le_ker_of_notMem
    (show f 1 ∉ (⊥ : Submodule ℂ R) from hn)
  let q := ∑ i, p i * C (L (v i))
  have hq (n : ℕ) : eval (n : ℂ) q = L (f n) := by
    rw [he]
    simp only [q,eval_finsetSum,eval_mul,eval_C,map_sum,map_smul,smul_eq_mul]
  have h₀ : q = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hi : Function.Injective (fun n : ℕ => ((m*n : ℕ) : ℂ)) :=
      fun _ _ he => Nat.eq_of_mul_eq_mul_left hm (Nat.cast_injective he)
    refine (Set.infinite_range_of_injective hi).mono ?_
    rintro _ ⟨n,rfl⟩
    exact (hq _).trans (by rw [hz,map_zero,eval_zero])
  apply hl
  change L (f 1) = 0
  rw [← hq,h₀,eval_zero]

variable [Fintype A] [DecidableEq A]

omit [Algebra ℂ R] in
theorem matrix_diff (M : Matrix A A R) (n d : ℕ) :
    (fwdDiff 1)^[d] (fun k : ℕ => M^k) n = M^n * (M-1)^d := by
  induction d generalizing n with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply',fwdDiff,ih,ih,pow_succ,pow_succ' (M-1),
      ← Matrix.sub_mul,← Matrix.mul_assoc,Matrix.mul_sub,Matrix.mul_one]

theorem polynomial_powers {M : Matrix A A R} {d : ℕ} (h : (M-1)^d = 0)
    (i j : A) : PolynomialSeq (fun n : ℕ => (M^n) i j) := by
  let f (n : ℕ) := M^n
  have hd : (fwdDiff 1)^[d] f = 0 := by
    funext n
    exact (matrix_diff M n d).trans (by rw [h,Matrix.mul_zero]; rfl)
  refine ⟨Fin d,inferInstance,fun t => choosePoly t,
    fun t => (fwdDiff 1)^[t.val] f 0 i j,fun n => ?_⟩
  have he := congrArg (fun X : Matrix A A R => X i j) (finite_difference hd n)
  rw [← Fin.sum_univ_eq_sum_range] at he
  simpa only [f,Matrix.sum_apply,Matrix.smul_apply,eval_choose,Nat.cast_smul_eq_nsmul] using he

end Holant.Words
