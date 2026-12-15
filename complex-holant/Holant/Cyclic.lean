import Holant.Scalars
import Holant.Exponential
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Prime sets of cyclic words

If the m-th powers of the eigenvalues generate a torsion-free monoid,
the powers of the matrix taken at multiples of m form a prime set. Here
prime means that a product of two polynomial tests vanishes throughout
the set only if one test vanishes throughout.
-/

open Matrix Module Polynomial
noncomputable section
namespace Holant.Words
open Classical

variable {V A U : Type} [AddCommGroup V] [Module ℂ V] {H : Submonoid ℂˣ}

def sample (T : End ℂ V) (L : V →ₗ[ℂ] ℂ) : V →ₗ[ℂ] (ℕ → ℂ) where
  toFun v n := L ((T^n) v)
  map_add' u v := by ext; simp
  map_smul' c v := by ext; simp

theorem sample_intertwine (T : End ℂ V) (L : V →ₗ[ℂ] ℂ) (z : ℂ) (v : V) (d : ℕ) :
    ((shift - z • 1)^d) (sample T L v) = sample T L (((T - z • 1)^d) v) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ',pow_succ' (T - z • 1),End.mul_apply,ih,End.mul_apply]
    funext n
    simp [sample,shift,pow_succ,End.mul_apply]

theorem eigen_of_mem {T : End ℂ V} {z : ℂ} {v : V}
    (hv : v ∈ T.maxGenEigenspace z) (hn : v ≠ 0) : T.HasEigenvalue z := by
  obtain ⟨d,hd⟩ := (End.mem_maxGenEigenspace _ _ _).mp hv
  rw [End.hasEigenvalue_iff,End.eigenspace_def]
  intro hz
  have hi := LinearMap.ker_eq_bot.mp hz
  apply hn
  clear hv hn
  induction d with
  | zero => simpa using hd
  | succ d ih =>
    rw [pow_succ',End.mul_apply] at hd
    exact ih (hi (hd.trans (map_zero _).symm))

theorem sample_exp [FiniteDimensional ℂ V] {m : ℕ} (T : End ℂ V)
    (h : ∀ z ∈ spectrum ℂ T, z ≠ 0 ∧ ∃ a : H, base a = z^m)
    (L : V →ₗ[ℂ] ℂ) (v : V) : Exp H (fun n => sample T L v (m*n)) := by
  have hv : v ∈ ⨆ z, T.maxGenEigenspace z := by rw [T.iSup_maxGenEigenspace_eq_top]; trivial
  have hz : Exp H (fun n => sample T L 0 (m*n)) := by
    simp only [map_zero,Pi.zero_apply]
    exact .const _ _
  induction hv using Submodule.iSup_induction' with
  | zero => exact hz
  | add v w _ _ hv hw =>
    simp only [map_add,Pi.add_apply]
    exact hv.add hw
  | mem z w hw =>
    by_cases hn : w = 0
    · exact hn.symm ▸ hz
    obtain ⟨hne,a,ha⟩ := h z (End.hasEigenvalue_iff_mem_spectrum.mp (eigen_of_mem hw hn))
    have hg : sample T L w ∈ shift.maxGenEigenspace z := by
      obtain ⟨d,hd⟩ := (End.mem_maxGenEigenspace _ _ _).mp hw
      exact (End.mem_maxGenEigenspace _ _ _).mpr ⟨d,by rw [sample_intertwine,hd,map_zero]⟩
    obtain ⟨p,hp⟩ := of_mem hne hg
    convert Exp.single a (p.comp (C (m : ℂ) * X)) using 1
    funext n
    rw [hp,expTerm,expTerm,ha,eval_comp,eval_mul,eval_C,eval_X,Nat.cast_mul,pow_mul]

def PrimeSet {I : Type} (coord : U → I → ℂ) (D : Set U) : Prop :=
  D.Nonempty ∧ ∀ p q : MvPolynomial I ℂ,
    (∀ x ∈ D, MvPolynomial.eval (coord x) p * MvPolynomial.eval (coord x) q = 0) →
      (∀ x ∈ D, MvPolynomial.eval (coord x) p = 0) ∨ ∀ x ∈ D, MvPolynomial.eval (coord x) q = 0

variable [Fintype A] [DecidableEq A] {M : Sq A}

theorem matrix_exp {m : ℕ} (hu : IsUnit M)
    (h : ∀ z ∈ spectrum ℂ M, ∃ a : H, base a = z^m) (i j : A) :
    Exp H (fun n => ((M^m)^n) i j) := by
  have hs (z) (hz : z ∈ spectrum ℂ (toLin' M)) : z ≠ 0 ∧ ∃ a : H, base a = z^m := by
    rw [spectrum_toLin'] at hz
    exact ⟨fun he => (spectrum.zero_notMem_iff _ |>.mpr hu) (he ▸ hz),h z hz⟩
  have he := sample_exp (toLin' M) hs (LinearMap.proj i) (Pi.single j 1)
  simpa only [sample,LinearMap.coe_mk,AddHom.coe_mk,← toLin'_pow,toLin'_apply,
    mulVec_single_one,LinearMap.proj_apply,col_apply,pow_mul] using he

theorem cyclic_prime {m : ℕ} [Monoid.FG H] [IsMulTorsionFree H] (hu : IsUnit M)
    (h : ∀ z ∈ spectrum ℂ M, ∃ a : H, base a = z^m) :
    PrimeSet entries (Set.range fun n : ℕ => (M^m)^n) := by
  refine ⟨Set.range_nonempty _,fun p q hpq => ?_⟩
  have ht (r : MvPolynomial (A × A) ℂ) := Exp.polynomial
    (u := fun n => entries ((M^m)^n)) (fun i => matrix_exp hu h i.1 i.2) r
  simpa only [Set.forall_mem_range] using
    (ht p).prime (ht q) (fun n => hpq _ (Set.mem_range_self n))

end Holant.Words
