import Holant.Interpolation
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Exponential polynomials via the translation operator

Each generalized eigenspace for translation on sequences is one
exponential base times polynomial sequences. We use both directions.
-/

open Module Polynomial
noncomputable section
namespace Holant.Words
open Classical

theorem finite_difference {V : Type*} [AddCommGroup V] {f : ℕ → V} {d : ℕ}
    (h : (fwdDiff 1)^[d] f = 0) (n : ℕ) :
    f n = ∑ i ∈ Finset.range d, n.choose i • (fwdDiff 1)^[i] f 0 := by
  have he := shift_eq_sum_fwdDiff_iter 1 f n 0
  simp only [nsmul_eq_mul,mul_one,zero_add,Nat.cast_id] at he
  rw [he]
  rcases le_total (n+1) d with hd|hd
  · apply Finset.sum_subset (Finset.range_mono hd)
    intro i _ hi
    rw [Nat.choose_eq_zero_of_lt (by simp at hi; omega),zero_smul]
  · symm
    apply Finset.sum_subset (Finset.range_mono hd)
    intro i _ hi
    have hi' : d ≤ i := by simpa using hi
    have hz : (fwdDiff 1)^[i] f = 0 := by
      rw [← Nat.sub_add_cancel hi',Function.iterate_add_apply,h]
      exact Function.iterate_fixed (by ext; simp [fwdDiff] : fwdDiff 1 (0 : ℕ → V) = 0) _
    rw [hz,Pi.zero_apply,smul_zero]

def choosePoly (i : ℕ) : ℂ[X] := descPochhammer ℂ i * C (i.factorial : ℂ)⁻¹

theorem eval_choose (n i : ℕ) : eval (n : ℂ) (choosePoly i) = (n.choose i : ℂ) := by
  rw [choosePoly,eval_mul,eval_C,Nat.cast_choose_eq_descPochhammer_div,div_eq_mul_inv]

def shift : End ℂ (ℕ → ℂ) where
  toFun f n := f (n+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def expTerm (z : ℂ) (p : ℂ[X]) (n : ℕ) := p.eval (n : ℂ) * z^n

theorem shift_diff (f : ℕ → ℂ) (z : ℂ) (i n : ℕ) :
    ((shift - z • 1)^i) (fun j => f j * z^j) n =
      (fwdDiff 1)^[i] f n * z^(n+i) := by
  induction i generalizing n with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',End.mul_apply,LinearMap.sub_apply,LinearMap.smul_apply,End.one_apply,
      Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Function.iterate_succ_apply']
    change ((shift - z • 1)^i) _ (n+1) - _ = _
    rw [ih,ih,fwdDiff,Nat.add_right_comm n 1 i,← Nat.add_assoc n i 1,pow_succ]
    ring

theorem exp_mem (z : ℂ) (p : ℂ[X]) : expTerm z p ∈ shift.maxGenEigenspace z := by
  rw [End.mem_maxGenEigenspace]
  refine ⟨p.natDegree+1,?_⟩
  let f (x : ℂ) := p.eval x
  have he (d n : ℕ) : (fwdDiff 1)^[d] (fun i : ℕ => f i) n =
      (fwdDiff 1)^[d] f (n : ℂ) := by
    induction d generalizing n with
    | zero => rfl
    | succ d ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',fwdDiff,ih,ih,
        Nat.cast_add,Nat.cast_one]
      rfl
  funext n
  rw [show expTerm z p = fun i : ℕ => f i * z^i from rfl,shift_diff,he]
  unfold f
  rw [p.fwdDiff_iter_degree_add_one_eq_zero,Pi.zero_apply,zero_mul]
  rfl

theorem of_mem {f : ℕ → ℂ} {z : ℂ} (hz : z ≠ 0) (h : f ∈ shift.maxGenEigenspace z) :
    ∃ p : ℂ[X], f = expTerm z p := by
  obtain ⟨d,hd⟩ := (End.mem_maxGenEigenspace _ _ _).mp h
  let g (i : ℕ) := f i / z^i
  have he : (fun i => g i * z^i) = f := funext fun _ => div_mul_cancel₀ _ (pow_ne_zero _ hz)
  have hg : (fwdDiff 1)^[d] g = 0 := by
    funext n
    have e := shift_diff g z d n
    rw [he,hd,Pi.zero_apply] at e
    exact (mul_eq_zero.mp e.symm).resolve_right (pow_ne_zero _ hz)
  refine ⟨∑ i ∈ Finset.range d, choosePoly i * C ((fwdDiff 1)^[i] g 0),?_⟩
  funext n
  rw [← he,expTerm]
  dsimp only
  rw [finite_difference hg n]
  simp only [eval_finsetSum,eval_mul,eval_C,eval_choose,nsmul_eq_mul]

end Holant.Words
