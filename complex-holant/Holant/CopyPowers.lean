import Holant.CopyExact

/-!
# Each trace iteration is polynomially accessible

Replace the inverse of the cup followed by the trace form by
nonnegative powers. With nilpotent errors the powers depend
polynomially on their exponents, so interpolation recovers the inverse.
-/

open Matrix
noncomputable section
namespace Holant.Jets.Multiplication
open Classical Words

variable {A R S : Type} [Fintype A] [DecidableEq A] [CommRing R] [CommRing S]

def advance (C : Matrix A A R) (L : Letters A R) (n : ℕ) : Letters A R :=
  fun i => (C * gram L)^n * C * cube L i

def sequence (C : Matrix A A R) (L : Letters A R) : List ℕ → Letters A R
  | [] => L
  | n :: ns => sequence C (advance C L n) ns

theorem image_sequence (f : R →+* S) (C : Matrix A A R) (L : Letters A R) (l : List ℕ) :
    image f (sequence C L l) = sequence (f.mapMatrix C) (image f L) l := by
  induction l generalizing L with
  | nil => rfl
  | cons n ns ih =>
    rw [sequence,sequence,ih]
    congr 1
    funext i
    change f.mapMatrix (advance C L n i) = _
    rw [advance,advance,map_mul,map_mul,map_pow,map_mul,gram_image,← cube_image]
    rfl

variable [Algebra ℂ R]

def PolyMat (M : ℕ → Matrix A A R) := ∀ i j, PolynomialSeq (fun n => M n i j)

omit [Fintype A] [DecidableEq A] in
theorem const_mat (X : Matrix A A R) : PolyMat (fun _ => X) := fun _ _ => .const _

omit [DecidableEq A] in
theorem PolyMat.mul {M N : ℕ → Matrix A A R} (h : PolyMat M) (g : PolyMat N) :
    PolyMat (fun n => M n * N n) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact PolynomialSeq.sum (v := fun n k => M n i k * N n k j)
    fun k => (h i k).mul (g k j)

omit [DecidableEq A] in
theorem PolyMat.tr {M : ℕ → Matrix A A R} (h : PolyMat M) :
    PolynomialSeq (fun n => (M n).trace) :=
  PolynomialSeq.sum (v := fun n i => M n i i) fun i => h i i

theorem PolyMat.pow {M : ℕ → Matrix A A R} (h : PolyMat M) (r : ℕ) :
    PolyMat (fun n => M n^r) := by
  induction r with
  | zero => simp only [pow_zero]; exact const_mat _
  | succ r ih => simp only [pow_succ]; exact ih.mul h

theorem sequence_poly (C : Matrix A A R) {L : ℕ → Letters A R}
    (h : ∀ i, PolyMat (fun n => L n i)) (l : List ℕ) (i : A) :
    PolyMat (fun n => sequence C (L n) l i) := by
  induction l generalizing L with
  | nil => exact h i
  | cons m l ih =>
    simp only [sequence]
    apply ih
    intro j
    have hg : PolyMat (fun n => gram (L n)) := fun i j => ((h i).mul (h j)).tr
    have hc : PolyMat (fun n => cube (L n) j) := fun k r =>
      (((h j).mul (h r)).mul (h k)).tr
    exact ((((const_mat C).mul hg).pow m).mul (const_mat C)).mul hc

theorem interpolation {e : R →ₐ[ℂ] ℂ} (he : Residue e) {C : Matrix A A R}
    (hc : e.mapMatrix C = 1) {L : Letters A R} (hl : Close e L) (n : ℕ)
    (f : Letters A R → R)
    (hp : ∀ T : ℕ → Letters A R, (∀ i, PolyMat (fun m => T m i)) →
      PolynomialSeq (fun m => f (T m)))
    (hz : ∀ l, f (sequence C L l) = 0) : f (step^[n] L) = 0 := by
  suffices ∀ l, f (sequence C (step^[n] L) l) = 0 from this []
  induction n with
  | zero => exact hz
  | succ n ih =>
    have hn (r : ℕ) : Close e (step^[r] L) := by
      induction r with
      | zero => exact hl
      | succ r hr => rw [Function.iterate_succ_apply']; exact hr.next he
    let M := step^[n] L
    let B := C * gram M
    have hb : e.mapMatrix B = 1 := by rw [show B = _ from rfl,map_mul,hc,(hn n).gram_one,Matrix.one_mul]
    have hu := he.det hb
    let T (m : ℕ) : Letters A R := fun i => B^m * B⁻¹ * C * cube M i
    have ht (i) : PolyMat (fun m => T m i) := by
      obtain ⟨d,hd,hk⟩ := he
      have hh : (B-1)^d = 0 := by
        have h₀ : e.mapMatrix (B-1) = 0 := by rw [map_sub,hb,map_one,sub_self]
        ext j k
        exact Ideal.mem_bot.mp (hk ▸ matrix_pow_ideal (J := RingHom.ker e.toRingHom)
          (fun r s => congrArg (fun H => H r s) h₀) d j k)
      have hm : PolyMat (fun m => B^m) := fun j k => polynomial_powers hh j k
      exact ((hm.mul (const_mat _)).mul (const_mat _)).mul (const_mat _)
    have h₀ : T 0 = step M := by
      funext i
      have hf : B⁻¹*C = (gram M)⁻¹ := by
        apply ((isUnit_iff_isUnit_det _).mpr (he.det (hn n).gram_one)).mul_right_cancel
        rw [Matrix.mul_assoc, nonsing_inv_mul _ (he.det (hn n).gram_one)]
        exact nonsing_inv_mul B hu
      simp only [T,pow_zero,Matrix.one_mul,hf,step]
    intro l
    rw [Function.iterate_succ_apply',← h₀]
    apply (hp _ (sequence_poly C ht l)).at_zero
    rintro (_|m) hpos
    · exact (lt_irrefl _ hpos).elim
    have hm : T (m+1) = advance C M m := by
      funext i
      simp only [T,pow_succ,Matrix.mul_assoc (B^m) B B⁻¹,mul_nonsing_inv B hu,Matrix.mul_one]
      rfl
    rw [hm]
    exact ih (m :: l)

end Holant.Jets.Multiplication
