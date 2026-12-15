import Holant.Scalars
import Mathlib.RingTheory.Nullstellensatz

/-!
# Simultaneous specialization of finite matrix data

A closed subfield admits a specialization of any finite tuple of entries
which preserves every polynomial equation over the subfield. We use a
relation to avoid choosing values outside the finitely generated algebra.
There is no assertion about preserving complex conjugates.
-/

open Matrix MvPolynomial
open scoped Kronecker
noncomputable section
namespace Holant

variable {k : Subfield ℂ} {I A B C D : Type}

structure Specialization (k : Subfield ℂ) (z : I → ℂ) where
  pt : I → k
  closed : ∀ p : MvPolynomial I k, aeval z p = 0 → aeval pt p = 0

namespace Specialization

theorem exists_pt (k : Subfield ℂ) [IsAlgClosed k] [Finite I] (z : I → ℂ) :
    Nonempty (Specialization k z) := by
  let f : MvPolynomial I k →ₐ[k] ℂ := aeval z
  obtain ⟨M,hm,hf⟩ := Ideal.exists_le_maximal _ (RingHom.ker_ne_top f)
  obtain ⟨x,rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal k hm
  exact ⟨⟨x,fun p hp => (mem_vanishingIdeal_singleton_iff x p).mp
    (hf (RingHom.mem_ker.mpr hp))⟩⟩

variable {z : I → ℂ} (s : Specialization k z)

def Rel (a b : ℂ) : Prop := ∃ p : MvPolynomial I k, aeval z p = a ∧ ↑(aeval s.pt p) = b

theorem var (i) : s.Rel (z i) (s.pt i) := ⟨X i,by simp,by simp⟩

theorem constant {a : ℂ} (h : a ∈ k) : s.Rel a a :=
  ⟨.C ⟨a,h⟩,by rw [aeval_C]; rfl,by simp⟩

variable {s} {a b c d : ℂ}

theorem Rel.mem (h : s.Rel a b) : b ∈ k := by
  obtain ⟨p,_,rfl⟩ := h
  exact (aeval s.pt p).property

theorem Rel.unique (h : s.Rel a b) (g : s.Rel a c) : b = c := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨q,hq,rfl⟩ := g
  have he := s.closed (p-q) (by rw [map_sub,hp,hq,sub_self])
  rw [map_sub] at he
  rw [sub_eq_zero.mp he]

theorem Rel.add (h : s.Rel a b) (g : s.Rel c d) : s.Rel (a+c) (b+d) := by
  obtain ⟨p,rfl,rfl⟩ := h
  obtain ⟨q,rfl,rfl⟩ := g
  exact ⟨p+q,by simp,by simp⟩

theorem Rel.mul (h : s.Rel a b) (g : s.Rel c d) : s.Rel (a*c) (b*d) := by
  obtain ⟨p,rfl,rfl⟩ := h
  obtain ⟨q,rfl,rfl⟩ := g
  exact ⟨p*q,by simp,by simp⟩

theorem sum [Fintype A] {f g : A → ℂ} (h : ∀ i, s.Rel (f i) (g i)) :
    s.Rel (∑ i, f i) (∑ i, g i) := by
  choose p hp hq using h
  exact ⟨∑ i, p i, by simp [hp], by simp only [map_sum]; simp at hq; simp [hq]⟩

variable (s) in
def Mat (M N : Matrix A B ℂ) : Prop := ∀ i j, s.Rel (M i j) (N i j)

variable {M M' : Matrix A B ℂ} {N N' : Matrix B C ℂ}

theorem Mat.over (h : s.Mat M M') : Over k M' := fun i j => (h i j).mem

theorem Mat.preserve (h : s.Mat M M') (hk : Over k M) : M' = M :=
  Matrix.ext fun i j => (h i j).unique (s.constant (hk _ _))


theorem Mat.mul [Fintype B] (h : s.Mat M M') (g : s.Mat N N') : s.Mat (M*N) (M'*N') :=
  fun i j => sum fun l => (h i l).mul (g l j)

theorem Mat.kron {L L' : Matrix C D ℂ} (h : s.Mat M M') (g : s.Mat L L') :
    s.Mat (M ⊗ₖ L) (M' ⊗ₖ L') :=
  fun i j => (h i.1 j.1).mul (g i.2 j.2)

variable (s) in
theorem const_mat (h : Over k M) : s.Mat M M := fun i j => s.constant (h i j)

end Specialization
end Holant
