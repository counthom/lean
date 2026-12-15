import Holant.PhaseDevice
import Holant.ResidualAcross

/-!
# Resolving several cut edges at once

Cut all the measured edges, leaving the tensor T on their two
boundaries. It can contain arbitrary contractions on the other wires.
An insertion on each cut edge is a Kronecker product in these indices.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Measurement.Closing
open Classical Residual

variable {E M : Type} [Fintype E] [DecidableEq E] {V L : E → Type}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Fintype (L i)]

abbrev Boundary (V : E → Type) := ∀ i, V i
abbrev Open (V : E → Type) := Sq (Boundary V)
abbrev Lines (V L : E → Type) := ∀ i, L i → Sq (V i)

def close (T : Open V) (K : ∀ i, Sq (V i)) : ℂ := (T * across K).trace

def choose (P : Lines V L) (x : Boundary L) := fun i => P i (x i)

/-- Local labels at the two ends are independent until the sum contracts
the line. A mismatch annihilates the corresponding term. -/
def term (T : Open V) (P : Lines V L) (x y : Boundary L) :=
  close T (fun i => P i (x i) * P i (y i))

omit [∀ i, Fintype (L i)] [∀ i, DecidableEq (V i)] in
theorem close_expand (T : Open V) (K : ∀ i, Sq (V i)) :
    close T K = ∑ x, ∑ y, T x y * ∏ i, K i (y i) (x i) := by
  simp only [close,Matrix.trace,diag_apply,mul_apply,across,of_apply]

omit [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)] in
theorem across_sum (P : Lines V L) : (∑ x, across (choose P x)) = across (fun i => ∑ j, P i j) := by
  ext a b
  simp only [Matrix.sum_apply,across,of_apply,choose]
  exact (Fintype.prod_sum (fun i j => P i j (a i) (b i))).symm

variable (T : Open V) {P : Lines V L} (h : ∀ i, Resolution (P i))

omit [∀ i, DecidableEq (V i)] in
theorem close_sum (P : Lines V L) :
    ∑ x, close T (choose P x) = close T (fun i => ∑ j, P i j) := by
  unfold close
  rw [← trace_sum,← Matrix.mul_sum,across_sum]

include h

theorem matching (x : Boundary L) : term T P x x = close T (choose P x) := by
  unfold term
  exact congrArg (close T) (funext fun i => ((h i).idempotent (x i)).eq)

theorem mismatch {x y : Boundary L} (e : x ≠ y) : term T P x y = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp e
  rw [term,close_expand]
  refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => mul_eq_zero_of_right _ ?_
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [(h i).disjoint _ _ hi]; rfl)

theorem total : ∑ x, term T P x x = T.trace := by
  simp_rw [matching T h]
  rw [close_sum]
  simp only [fun i => (h i).complete,close,across_one,Matrix.mul_one]

end Holant.Measurement.Closing
