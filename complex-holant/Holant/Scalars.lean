import Holant.Spectral
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Fields of definition

The eigenvectors used in the analysis need not be named by a rule.
All that matters for a spectral substitution is that the eigenvalues
and their new values lie in the coefficient field.
-/

open Matrix Polynomial
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Holant
open Classical

variable {I A B C : Type} {k : Subfield ℂ}

/-- Entries of a rectangular matrix in the coefficient field. -/
def Over (k : Subfield ℂ) (M : Matrix A B ℂ) : Prop := ∀ i j, M i j ∈ k

theorem Over.mul [Fintype B] {M : Matrix A B ℂ} {N : Matrix B C ℂ}
    (h : Over k M) (g : Over k N) : Over k (M * N) :=
  fun i j => k.sum_mem fun r _ => k.mul_mem (h i r) (g r j)

theorem Over.one [DecidableEq A] : Over k (1 : Sq A) := by
  intro i j
  rw [one_apply]
  split <;> simp

theorem Over.pow [Fintype A] [DecidableEq A] {M : Sq A} (h : Over k M) (n : ℕ) :
    Over k (M ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact .one
  | succ n ih => rw [pow_succ]; exact ih.mul h

/-- Interpolation with values in a subfield. Individual coefficients of the
exponential sums need not be in the subfield. -/
theorem interpolate_mem (s : Finset I) (z a : I → ℂ) (f : ℂ → ℂ)
    (hz : ∀ i, z i ∈ k) (hf : ∀ i, f (z i) ∈ k)
    (h : ∀ n : ℕ, ∑ i ∈ s, a i * z i ^ n ∈ k) : ∑ i ∈ s, a i * f (z i) ∈ k := by
  induction s using Finset.induction_on generalizing a f with
  | empty => simp
  | @insert i s hi ih =>
    have h₀ : a i + ∑ j ∈ s, a j ∈ k := by simpa [hi] using h 0
    have hh (n : ℕ) : ∑ j ∈ s, (a j * (z j - z i)) * z j ^ n ∈ k := by
      have hh' := k.sub_mem (h (n+1)) (k.mul_mem (h n) (hz i))
      rw [Finset.sum_insert hi, Finset.sum_insert hi, add_mul, add_sub_add_comm,
        show a i * z i ^ (n + 1) - a i * z i ^ n * z i = 0 by ring, zero_add,
        Finset.sum_mul, ← Finset.sum_sub_distrib] at hh'
      convert hh' using 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hm := ih (fun j => a j * (z j - z i))
      (fun x => (f x - f (z i)) / (x - z i))
      (fun j => k.div_mem (k.sub_mem (hf j) (hf i)) (k.sub_mem (hz j) (hz i))) hh
    have he (j) :
        a j * (z j - z i) * ((f (z j) - f (z i)) / (z j - z i)) =
          a j * f (z j) - a j * f (z i) := by
      by_cases hj : z j = z i
      · simp [hj]
      rw [mul_assoc, mul_div_cancel₀ _ (sub_ne_zero.mpr hj), mul_sub]
    simp only [he, Finset.sum_sub_distrib, ← Finset.sum_mul] at hm
    rw [Finset.sum_insert hi]
    convert k.add_mem (k.mul_mem h₀ (hf i)) hm using 1
    ring

variable [Fintype I] [DecidableEq I] {M : Sq I}

theorem Over.diagIn_map {U : unitary (Sq I)} {d : I → ℂ}
    (h : Over k (diagIn U d)) (hd : ∀ i, d i ∈ k)
    (f : ℂ → ℂ) (hf : ∀ i, f (d i) ∈ k) : Over k (diagIn U (fun i => f (d i))) := by
  intro i j
  rw [diagIn_entry]
  apply interpolate_mem _ d _ f hd hf
  intro n
  have hn := h.pow n i j
  rw [diagIn_pow, diagIn_entry] at hn
  exact hn

variable [IsAlgClosed k]

theorem root_mem {p : Polynomial k} (hp : p ≠ 0) {x : ℂ}
    (hx : (p.map k.subtype).IsRoot x) : x ∈ k := by
  obtain ⟨y,rfl⟩ := (IsAlgClosed.splits p).mem_range_of_isRoot hp hx
  exact y.property

theorem sqrt_mem {x : ℝ} (hx : 0 ≤ x) (h : (↑x : ℂ) ∈ k) :
    (↑(Real.sqrt x) : ℂ) ∈ k := by
  let c : k := ⟨x,h⟩
  apply root_mem (p := X ^ 2 - C c) (monic_X_pow_sub_C c (by decide : 2 ≠ 0)).ne_zero
  simp [Polynomial.IsRoot, ← Complex.ofReal_pow, Real.sq_sqrt hx, c]

theorem Over.eigenvalues (h : Over k M) (hm : M.IsHermitian) (i : I) :
    (↑(hm.eigenvalues i) : ℂ) ∈ k := by
  let B : Matrix I I k := Matrix.of fun i j => ⟨M i j, h i j⟩
  apply root_mem (charpoly_monic B).ne_zero
  rw [← charpoly_map, show B.map k.subtype = M by rfl, ← mem_spectrum_iff_isRoot_charpoly,
    hm.spectrum_eq_image_range]
  exact ⟨_, ⟨i,rfl⟩, rfl⟩

theorem Over.spectral (h : Over k M) (hm : M.IsHermitian)
    (f : ℂ → ℂ) (hf : ∀ i, f (hm.eigenvalues i) ∈ k) :
    Over k (diagIn hm.eigenvectorUnitary fun i => f ↑(hm.eigenvalues i)) := by
  have he : M = diagIn hm.eigenvectorUnitary (fun i => ↑(hm.eigenvalues i)) :=
    hm.spectral_theorem
  rw [he] at h
  exact h.diagIn_map (fun i => Over.eigenvalues (he.symm ▸ h) hm i) f hf

theorem Over.sqrt (h : Over k M) (hm : M.PosSemidef) : Over k (CFC.sqrt M) := by
  rw [sqrt_eq_diag hm]
  simpa only [Complex.ofReal_re] using h.spectral hm.1
    (fun z => ↑(Real.sqrt z.re)) (fun i => by
      simp only [Complex.ofReal_re]
      exact sqrt_mem (hm.eigenvalues_nonneg i) (h.eigenvalues hm.1 i))

/-- The algebraic numbers inside the chosen copy of the complex field. -/
abbrev algNumbers : Subfield ℂ := (algebraicClosure ℚ ℂ).toSubfield

instance algNumbers_closed : IsAlgClosed algNumbers := by
  change IsAlgClosed ↥(algebraicClosure ℚ ℂ)
  exact (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed

end Holant
