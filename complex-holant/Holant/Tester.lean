import Holant.Rectangular
import Holant.ResidualCharpoly

/-!
# Multiplication seen by a single tester

The matrix K records all two-sided contexts. An inner inverse J gives
operators on the original word space. They multiply exactly and give
the tester a faithful view modulo its two-sided kernel. The coefficient
vectors below are used only for the proof, never as gates.
-/

open Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Holant
open Classical

variable {A I : Type} [Fintype I] [Fintype A] [DecidableEq A]

def blend (F : I → Sq A) (u : I → ℂ) := ∑ i, u i • F i

def Spans (F : I → Sq A) (S : Subalgebra ℂ (Sq A)) : Prop :=
  Submodule.span ℂ (Set.range F) = S.toSubmodule

variable {F : I → Sq A} {S : Subalgebra ℂ (Sq A)} {X Y : Sq A}

theorem Spans.rep (s : Spans F S) (h : X ∈ S) : ∃ u, blend F u = X :=
  (Submodule.mem_span_range_iff_exists_fun ℂ).mp (by rwa [s])

omit [Fintype I] in
theorem Spans.mem (s : Spans F S) (i) : F i ∈ S := by
  change F i ∈ S.toSubmodule
  rw [← s]
  exact Submodule.subset_span ⟨_,rfl⟩

theorem Spans.mix (s : Spans F S) (u) : blend F u ∈ S := by
  change blend F u ∈ S.toSubmodule
  rw [← s]
  exact (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨u,rfl⟩

namespace Tester
variable (F : I → Sq A) (T : Sq A)

def probe (Z : Sq A) (i : I × I) := (T * F i.1 * Z * F i.2).trace
def K : Matrix (I × I) I ℂ := Matrix.of fun i j => probe F T (F j) i
def D : Sq (I × I) := Matrix.of fun i j => probe F T (F j.1 * F j.2) i
def context (X : Sq A) : Matrix (I × I) I ℂ :=
  Matrix.of fun i j => probe F T (X * F j) i

variable {F T} {J : Matrix I (I × I) ℂ}

omit [DecidableEq A] in
theorem K_apply (u : I → ℂ) : K F T *ᵥ u = probe F T (blend F u) := by
  funext i
  simp only [K,probe,blend,mulVec,dotProduct,of_apply,Matrix.mul_sum,Matrix.mul_smul,Matrix.sum_mul,
    Matrix.smul_mul,trace_sum,trace_smul,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq A] in
theorem context_apply (X : Sq A) (u : I → ℂ) :
    context F T X *ᵥ u = probe F T (X * blend F u) := by
  funext i
  simp only [context,probe,blend,mulVec,dotProduct,of_apply,Matrix.mul_sum,Matrix.mul_smul,
    Matrix.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq A] in
theorem expand_right (u : I → ℂ) (X Y : Sq A) :
    (X * blend F u * Y).trace = ∑ i, u i * (X * F i * Y).trace := by
  simp only [blend,Matrix.mul_sum,Matrix.mul_smul,Matrix.sum_mul,Matrix.smul_mul,trace_sum,
    trace_smul,smul_eq_mul]

theorem probe_ext (s : Spans F S) (h : probe F T X = probe F T Y) {U V : Sq A}
    (hu : U ∈ S) (hv : V ∈ S) : (T * U * X * V).trace = (T * U * Y * V).trace := by
  obtain ⟨u,rfl⟩ := s.rep hu
  obtain ⟨v,rfl⟩ := s.rep hv
  simp only [blend,Matrix.mul_sum,Matrix.mul_smul,Matrix.sum_mul,Matrix.smul_mul,trace_sum,
    trace_smul,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (_ * ·) (Finset.sum_congr rfl fun j _ => congrArg (_ * ·) (congrFun h (j,i)))

theorem probe_left (s : Spans F S) (h : probe F T X = probe F T Y) {U : Sq A}
    (hu : U ∈ S) : probe F T (U * X) = probe F T (U * Y) := by
  funext i
  simpa only [probe,Matrix.mul_assoc] using probe_ext s h (S.mul_mem (s.mem i.1) hu) (s.mem i.2)

variable (F T J)
def L (X : Sq A) := J * context F T X
variable {F T J}

theorem evaluates (s : Spans F S) (h : InnerInverse (K F T) J) (hx : X ∈ S) (u) :
    probe F T (blend F (L F T J X *ᵥ u)) = probe F T (X * blend F u) := by
  obtain ⟨v,hv⟩ := s.rep (S.mul_mem hx (s.mix u))
  rw [← K_apply,L,← mulVec_mulVec,context_apply,← hv,← K_apply,h.range]

theorem L_mul (s : Spans F S) (h : InnerInverse (K F T) J) (hx : X ∈ S) (hy : Y ∈ S) :
    L F T J X * L F T J Y = L F T J (X * Y) := by
  apply Matrix.mulVec_injective
  funext u
  rw [← mulVec_mulVec]
  conv_lhs => arg 1; unfold L
  conv_rhs => unfold L
  rw [← mulVec_mulVec,← mulVec_mulVec,context_apply,context_apply,Matrix.mul_assoc X Y]
  exact congrArg J.mulVec (probe_left s (evaluates s h hy u) hx)

omit [DecidableEq A] in
theorem L_zero : L F T J 0 = 0 := by
  have he : context F T 0 = 0 := by ext; simp [context,probe]
  rw [L,he,Matrix.mul_zero]

omit [DecidableEq A] in
theorem L_slice (u : I → ℂ) :
    L F T J (blend F u) = sliceOne (J * D F T)ᵀ u := by
  ext i j
  rw [L,mul_apply,sliceOne,of_apply]
  simp only [transpose_apply,mul_apply,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [context,D,probe,of_apply,blend,Matrix.sum_mul,Matrix.smul_mul,
    Matrix.mul_smul,trace_sum,trace_smul,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Tester
end Holant
