import Holant.Tester

/-!
# The trace radical vanishes

Each tester supplies a regular image of the word algebra. If X is in
the trace radical, all X Y are nilpotent. In a regular image an inner
inverse Y makes X Y idempotent as well. This argument uses neither
quotient coordinates nor a decomposition of the ambient representation.
-/
open Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Holant
open Classical

variable {A I : Type} [Fintype I] [Fintype A] [DecidableEq A]
  {F : I → Sq A} {S : Subalgebra ℂ (Sq A)} {X Y T : Sq A}

def TraceFaithful (S : Subalgebra ℂ (Sq A)) : Prop :=
  ∀ X ∈ S, (∀ Y ∈ S, (X * Y).trace = 0) → X = 0

def Separates (S : Subalgebra ℂ (Sq A)) (D : Set (Sq A)) : Prop :=
  ∀ X ∈ S, (∀ T ∈ D, (T * X).trace = 0) → X = 0

theorem TraceFaithful.separates (h : TraceFaithful S) : Separates S S :=
  fun X hx e => h X hx (fun Y hy => (trace_mul_comm _ _).trans (e Y hy))

namespace Tester

variable {J : Matrix I (I × I) ℂ} (s : Spans F S) (h : InnerInverse (K F T) J)
include s h

theorem L_regular (ht : Triangle (J * D F T)ᵀ) (hx : X ∈ S) :
    ∃ Y ∈ S, InnerInverse (L F T J X) (L F T J Y) := by
  obtain ⟨e,he⟩ := s.rep S.one_mem
  obtain ⟨x,hx'⟩ := s.rep hx
  have he' : sliceOne (J * D F T)ᵀ e = L F T J 1 := by rw [← L_slice,he]
  have hx'' : sliceOne (J * D F T)ᵀ x = L F T J X := by rw [← L_slice,hx']
  obtain ⟨y,hy⟩ := ht.regular e x
    (by rw [he',hx'',L_mul s h S.one_mem hx,Matrix.one_mul])
    (by rw [he',hx'',L_mul s h hx S.one_mem,Matrix.mul_one])
  rw [hx'',← L_slice] at hy
  exact ⟨_,s.mix y,hy⟩

theorem L_nilpotent (hx : X ∈ S) (hn : IsNilpotent X) : IsNilpotent (L F T J X) := by
  obtain ⟨m,hm⟩ := hn
  have he (n : ℕ) : L F T J X ^ (n + 1) = L F T J (X ^ (n+1)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,ih,L_mul s h (S.pow_mem hx _) hx,pow_succ X (n+1)]
  exact ⟨m+1,by rw [he,pow_succ,hm,Matrix.zero_mul,L_zero]⟩

theorem L_detects (hx : X ∈ S) (hz : L F T J X = 0) : (T * X).trace = 0 := by
  obtain ⟨e,he⟩ := s.rep S.one_mem
  have hu := evaluates s h hx e
  have hv : blend F 0 = 0 := by simp [blend]
  rw [hz,zero_mulVec,hv,he,Matrix.mul_one] at hu
  simpa using probe_ext s hu.symm S.one_mem S.one_mem

theorem radical_test (ht : Triangle (J * D F T)ᵀ) (hx : X ∈ S)
    (hz : ∀ Y ∈ S, (X * Y).trace = 0) : (T * X).trace = 0 := by
  obtain ⟨Y,hy,hr⟩ := L_regular s h ht hx
  have hn : IsNilpotent (X * Y) := by
    apply Residual.nilpotent_of_trace_radical
    have hu : Algebra.adjoin ℂ {X * Y} ≤ S :=
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr (S.mul_mem hx hy))
    intro Z hZ
    rw [Matrix.mul_assoc]
    exact hz _ (S.mul_mem hy (hu hZ))
  have hi : IsIdempotentElem (L F T J X * L F T J Y) := by
    unfold IsIdempotentElem
    rw [← Matrix.mul_assoc,hr]
  have hh := L_nilpotent s h (S.mul_mem hx hy) hn
  rw [← L_mul s h hx hy] at hh
  have he := hi.eq_zero_of_isNilpotent hh
  apply L_detects s h hx
  exact hr.symm.trans (by rw [he,Matrix.zero_mul])

end Tester

theorem Spans.faithful {𝒯 : Set (Sq A)} (s : Spans F S) (e : Separates S 𝒯)
    (h : ∀ T ∈ 𝒯, ∃ J, InnerInverse (Tester.K F T) J ∧ Triangle (J * Tester.D F T)ᵀ) :
    TraceFaithful S := by
  intro X hx hz
  apply e _ hx
  intro T ht
  obtain ⟨J,g,hh⟩ := h T ht
  exact Tester.radical_test s g hh hx hz

end Holant
