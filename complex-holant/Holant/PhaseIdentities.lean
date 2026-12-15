import Holant.PhaseContraction

/-!
# The two exact contraction identities

The first computation takes equally oriented copies with the same
local labels. The second uses a single copy and an independent network
of opposite auxiliary strands. Both allow arbitrary remaining edges.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Measurement.Closing
open Classical Residual

variable {E M : Type} [Fintype E] [DecidableEq E] {V L : E → Type}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Fintype (L i)]

abbrev CopiesOf (V : E → Type) (M : Type) := fun i => M → V i
abbrev Doubled (V : E → Type) := fun i => V i × V i

def byCopy (V : E → Type) (M : Type) : Boundary (CopiesOf V M) ≃ (M → Boundary V) where
  toFun x j i := x i j
  invFun x i j := x j i
  left_inv _ := rfl
  right_inv _ := rfl

def bySide (V : E → Type) : Boundary (Doubled V) ≃ Boundary V × Boundary V where
  toFun x := (fun i => (x i).1,fun i => (x i).2)
  invFun x i := (x.1 i,x.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

theorem reindexed_trace {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B) (X : Sq B) :
    (X.submatrix e e).trace = X.trace := e.sum_comp (fun i => X i i)

variable (T : Open V) [Fintype M] [DecidableEq M]

def copies (T : Open V) (M : Type) [Fintype M] : Open (CopiesOf V M) :=
  (tensor (fun _ : M => T)).submatrix (byCopy V M) (byCopy V M)

def auxiliary (T A : Open V) : Open (Doubled V) :=
  (T ⊗ₖ A).submatrix (bySide V) (bySide V)

omit [∀ i, DecidableEq (V i)] in
theorem copies_trace : (copies T M).trace = T.trace ^ Fintype.card M := by
  rw [copies,reindexed_trace,tensor_trace]
  simp

omit [∀ i, DecidableEq (V i)] in
theorem auxiliary_trace (A : Open V) : (auxiliary T A).trace = T.trace * A.trace := by
  rw [auxiliary,reindexed_trace,trace_kronecker]

theorem equal_copy {P : Lines (CopiesOf V M) L} (h : ∀ i, Resolution (P i)) :
    ∑ x, term (copies T M) P x x = T.trace ^ Fintype.card M :=
  (total _ h).trans (copies_trace T)

theorem support [Nonempty M] {P : Lines (CopiesOf V M) L} (h : ∀ i, Resolution (P i)) :
    (∑ x, term (copies T M) P x x) ≠ 0 ↔ T.trace ≠ 0 := by
  rw [equal_copy T h,Ne,pow_eq_zero_iff (Fintype.card_ne_zero : Fintype.card M ≠ 0)]

theorem witness [Nonempty M] {P : Lines (CopiesOf V M) L} (h : ∀ i, Resolution (P i))
    (e : T.trace ≠ 0) : ∃ x, term (copies T M) P x x ≠ 0 := by
  by_contra! hzero
  exact (support T h).mpr e (Finset.sum_eq_zero fun x _ => hzero x)

theorem opposite (A : Open V) {Q : Lines (Doubled V) L} (h : ∀ i, Resolution (Q i)) :
    ∑ x, term (auxiliary T A) Q x x = T.trace * A.trace :=
  (total _ h).trans (auxiliary_trace T A)

theorem single (A : Open V) (ha : A.trace ≠ 0)
    {Q : Lines (Doubled V) L} (h : ∀ i, Resolution (Q i)) :
    T.trace = (∑ x, term (auxiliary T A) Q x x) / A.trace := by
  rw [opposite T A h,mul_div_cancel_right₀ _ ha]

end Holant.Measurement.Closing
