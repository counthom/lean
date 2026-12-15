import Holant.PrimePieces
import Holant.JetPolynomials
import Mathlib.RingTheory.Filtration

/-!
# Power tests on a prime piece through identity

Let S contain identity and have prime ideal of relations. If p vanishes
on all positive multiples of a fixed power as well as identity, then it
vanishes on S. Work in the coordinate ring modulo powers of the ideal of
identity and apply interpolation followed by Krull intersection.
-/

open Matrix MvPolynomial
noncomputable section
namespace Holant.Words
open Classical

variable {A R B : Type} [CommRing R] [CommRing B] [Algebra ℂ R] [Algebra ℂ B]

def atMatrix (p : MvPolynomial (A × A) ℂ) (M : Matrix A A R) :=
  aeval (fun i => M i.1 i.2) p

variable [Fintype A] [DecidableEq A]

theorem test_map (f : R →ₐ[ℂ] B) (p : MvPolynomial (A × A) ℂ) (M : Matrix A A R) :
    f (atMatrix p M) = atMatrix p (f.mapMatrix M) := by
  change (f.comp (aeval (fun i : A × A => M i.1 i.2))) p = _
  rw [comp_aeval]
  rfl

omit [Algebra ℂ R] in
theorem matrix_pow_ideal {J : Ideal R} {M : Matrix A A R} (h : ∀ i j, M i j ∈ J)
    (d : ℕ) (i j : A) : (M^d) i j ∈ J^d := by
  induction d generalizing i j with
  | zero => simp [Ideal.one_eq_top]
  | succ d ih =>
    rw [pow_succ,pow_succ,mul_apply]
    exact Ideal.sum_mem _ (fun k _ => Ideal.mul_mem_mul (ih i k) (h k j))

theorem jet_test [IsDomain R] [IsNoetherianRing R] {J : Ideal R} (hj : J ≠ ⊤)
    (M : Matrix A A R) (h : ∀ i j, (M-1) i j ∈ J) {m : ℕ} (hm : 0 < m)
    (p : MvPolynomial (A × A) ℂ) (hz : ∀ n : ℕ, atMatrix p (M^(m*n)) = 0) :
    atMatrix p M = 0 := by
  suffices atMatrix p M ∈ ⨅ d : ℕ, J ^ d by
    rwa [Ideal.iInf_pow_eq_bot_of_isDomain J hj,Ideal.mem_bot] at this
  apply Ideal.mem_iInf.mpr
  intro d
  let f := Ideal.Quotient.mkₐ ℂ (J^d)
  have he : (f.mapMatrix M - 1)^d = 0 := by
    rw [← map_one f.mapMatrix,← map_sub,← map_pow]
    ext i j
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (matrix_pow_ideal h d i j)
  have hp := PolynomialSeq.test (x := fun (n : ℕ) (i : A × A) => (f.mapMatrix M ^ n) i.1 i.2)
    (fun i => polynomial_powers he _ _) p
  have hh (n : ℕ) : atMatrix p (f.mapMatrix M ^ (m*n)) = 0 := by
    rw [← map_pow,← test_map, hz,map_zero]
  have hv : atMatrix p (f.mapMatrix M ^ 1) = 0 := hp.vanish hm hh
  rw [pow_one,← test_map] at hv
  exact Ideal.Quotient.eq_zero_iff_mem.mp hv

def formalMatrix (A : Type) : Matrix A A (MvPolynomial (A × A) ℂ) :=
  Matrix.of fun i j => X (i,j)

theorem at_power (M : Sq A) (p : MvPolynomial (A × A) ℂ) (n : ℕ) :
    eval (entries M) (atMatrix p (formalMatrix A ^ n)) = eval (entries (M^n)) p := by
  let f : MvPolynomial (A × A) ℂ →ₐ[ℂ] ℂ := aeval (entries M)
  have hf : f.mapMatrix (formalMatrix A) = M := by
    ext i j
    exact aeval_X _ _
  rw [← aeval_eq_eval,← aeval_eq_eval]
  change f _ = _
  rw [test_map,map_pow,hf]
  rfl

theorem PrimeSet.power_test {S : Set (Sq A)} (hs : PrimeSet entries S) (ho : 1 ∈ S)
    {m : ℕ} (hm : 0 < m) (p : MvPolynomial (A × A) ℂ)
    (h : ∀ M ∈ S, ∀ n : ℕ, eval (entries (M^(m*n))) p = 0) :
    ∀ M ∈ S, eval (entries M) p = 0 := by
  let I := ideal entries S
  have : I.IsPrime := hs.prime
  let f := Ideal.Quotient.mkₐ ℂ I
  let g := Ideal.Quotient.lift I (eval (entries (1 : Sq A))) (fun _ hp => mem_ideal.mp hp 1 ho)
  let Y := f.mapMatrix (formalMatrix A)
  have hg (i j : A) : (Y - 1) i j ∈ RingHom.ker g := by
    rw [RingHom.mem_ker,Matrix.sub_apply,map_sub]
    have he : g (Y i j) = (1 : Sq A) i j := eval_X _
    rw [he,one_apply,one_apply]
    split <;> simp
  have hz (n : ℕ) : atMatrix p (Y^(m*n)) = 0 := by
    unfold Y
    rw [← map_pow,← test_map]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_ideal.mpr fun M hM =>
      (at_power M p _).trans (h M hM n))
  have he := jet_test (RingHom.ker_ne_top g) Y hg hm p hz
  change atMatrix p (f.mapMatrix (formalMatrix A)) = 0 at he
  rw [← test_map] at he
  intro M hM
  have ht := mem_ideal.mp (Ideal.Quotient.eq_zero_iff_mem.mp he) M hM
  have ea := at_power M p 1
  rw [pow_one,pow_one] at ea
  exact ea.symm.trans ht

end Holant.Words
