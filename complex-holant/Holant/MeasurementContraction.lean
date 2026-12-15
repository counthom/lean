import Holant.MeasurementBendTrace

/-!
# Realignment and contraction on two positions

Composition on the space of matrices is contraction on the two original
slots. Tracing either slot gives the action on the scalar line or its
bilinear dual. Swapping both slots supplies the Hilbert-space adjoint
from the chosen proof adjoint of the two-copy algebra.
-/

namespace Holant.Measurement
open Matrix
open scoped Kronecker
noncomputable section

variable {T D : Type} [Fintype T]

def traceLast (X : Sq (T × T)) : Sq T :=
  of fun i j => ∑ s, X (i, s) (j, s)

def contract (X Y : Sq (T × T)) : Sq (T × T) :=
  realigned (uncouple X * uncouple Y)

theorem contract_apply (X Y : Sq (T × T)) (i j k l) :
    contract X Y (i, j) (k, l) = ∑ r, ∑ s, X (i, s) (k, r) * Y (r, j) (s, l) := by
  rw [contract, realigned_entry, mul_apply, Fintype.sum_prod_type]
  rfl

theorem traceLast_trace (X : Sq (T × T)) : (traceLast X).trace = X.trace := by
  simp only [trace, traceLast, of_apply, diag_apply, Fintype.sum_prod_type]

theorem reverse_trace (X : Sq (T × T)) : (reversePair X).trace = X.trace :=
  (Equiv.prodComm T T).sum_comp (fun i => X i i)

theorem traceLast_kron (X Y : Sq T) : traceLast (X ⊗ₖ Y) = Y.trace • X := by
  ext i j
  simp [traceLast, trace, ← Finset.mul_sum, mul_comm]

theorem uncouple_trace (X : Sq (T × T)) (Z : Sq T) :
    (act (uncouple X) Z).trace = (traceLast (reversePair X) * Z).trace := by
  induction X using kron_induction with
  | zero =>
    simp [traceLast, reversePair, act, uncouple, flat, mulVec, dotProduct, square, mul_apply,
      trace]
  | add X Y hx hy =>
    have hu : uncouple (X + Y) = uncouple X + uncouple Y := rfl
    have hr : traceLast (reversePair (X + Y)) = traceLast (reversePair X) +
        traceLast (reversePair Y) := by
      ext
      simp [traceLast, reversePair, Finset.sum_add_distrib]
    have hadd : act (uncouple X + uncouple Y) Z =
        act (uncouple X) Z + act (uncouple Y) Z := by
      apply flat_injective
      rw [flat_act, flat_add, flat_act, flat_act, add_mulVec]
    rw [hu, hr, hadd, Matrix.add_mul, trace_add, trace_add, hx, hy]
  | kron X Y =>
    rw [act_bilinear, reverse_kron, traceLast_kron, Matrix.smul_mul, trace_smul,
      trace_smul, smul_eq_mul, smul_eq_mul, mul_comm]

variable [DecidableEq T]

theorem uncouple_one (X : Sq (T × T)) : act (uncouple X) 1 = traceLast X := by
  ext i j
  change (uncouple X *ᵥ flat 1) (i,j) = _
  simp [uncouple, mulVec, dotProduct, flat, one_apply, Fintype.sum_prod_type, traceLast]

omit [Fintype T] in
theorem exchange_entry (x y : T × T) :
    realigned (1 : Super T T) x y = if x.swap = y then 1 else 0 := by
  obtain ⟨i, j⟩ := x
  obtain ⟨k, l⟩ := y
  simp only [realigned_entry, one_apply, Prod.swap_prod_mk, Prod.mk.injEq, and_comm,
    eq_comm (a := j)]

theorem exchange_reverse (X : Sq (T × T)) :
    realigned (1 : Super T T) * X * realigned (1 : Super T T) = reversePair X := by
  have he (x y : T × T) : realigned (1 : Super T T) x y = if x = y.swap then 1 else 0 := by
    rw [exchange_entry]
    simp [Prod.swap_eq_iff_eq_swap]
  ext i j
  rw [mul_apply]
  simp only [he, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp [mul_apply, exchange_entry, reversePair]

theorem realigned_scalarLine :
    realigned (scalarLine T) = (Fintype.card T : ℂ)⁻¹ • (1 : Sq (T × T)) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [realigned_entry, scalarLine, one_apply, Prod.mk.injEq, ite_and]
  split_ifs <;> simp_all

omit [Fintype T] [DecidableEq T] in
theorem realigned_adjoint (P : Super T T) :
    realigned (Pᴴ) = reversePair (realigned P)ᴴ := rfl

variable [Fintype D] [DecidableEq D]

omit [DecidableEq T] in
theorem traceLast_lifted (X : Sq (T × T)) :
    traceLast (lifted D X) = (Fintype.card D : ℂ) • ((1 : Sq D) ⊗ₖ traceLast X) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases h : a = b <;>
    simp [traceLast, lifted, liftBlock, Fintype.sum_prod_type, one_apply, h]

omit [DecidableEq T] in
theorem contract_lifted (X Y : Sq (T × T)) :
    contract (lifted D X) (lifted D Y) = (Fintype.card D : ℂ) • lifted D (contract X Y) := by
  ext ⟨⟨a, i⟩, ⟨b, j⟩⟩ ⟨⟨c, k⟩, ⟨d, l⟩⟩
  rw [contract_apply]
  by_cases h : a = c <;> by_cases g : b = d <;>
    simp [lifted, liftBlock, h, g, Fintype.sum_prod_type, ite_mul, mul_ite, contract_apply]

end
end Holant.Measurement
