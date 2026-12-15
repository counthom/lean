import Holant.MeasurementContraction
import Holant.MeasurementCentral

/-!
# Bilinear trace identities for the second basis lemma

The bilinear transpose on matrix space is a permutation of the four
slots. Its use avoids choosing a positive frame on the second factor.
Bending an arbitrary idempotent gives a product with this transpose
whose trace is the rank of the original idempotent.
-/

namespace Holant.Measurement
open Matrix
noncomputable section

variable {T : Type}

def traceDual (P : Super T T) : Super T T := uncouple (reversePair (realigned P))

theorem traceDual_apply (P : Super T T) (i j k l) :
    traceDual P (i, j) (k, l) = P (l, k) (j, i) := rfl

theorem traceDual_smul (c : ℂ) (P : Super T T) :
    traceDual (c • P) = c • traceDual P := rfl

theorem traceDual_bend (P : Super T T) :
    bend (reversePair (realigned P)) = traceDual (shuffle P) := rfl

variable [Fintype T]

theorem trace_uncouple_product (X Y : Sq (T × T)) :
    (uncouple X * uncouple Y).trace = (X * reversePair Y).trace := by
  let e : ((T × T) × T × T) ≃ ((T × T) × T × T) :=
    { toFun := fun z => ((z.1.1, z.2.2), (z.1.2, z.2.1))
      invFun := fun z => ((z.1.1, z.2.1), (z.2.2, z.1.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simp only [trace, diag_apply, mul_apply, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun _ => rfl

theorem trace_bent_product (P Q : Super T T) :
    (shuffle P * traceDual (shuffle Q)).trace = (P * Q).trace := by
  simp only [trace, diag_apply, mul_apply, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.prodProdProdComm T T T T) _ _ fun _ => rfl

variable [DecidableEq T]

omit [Fintype T] in
theorem traceDual_one : traceDual (1 : Super T T) = 1 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [traceDual_apply, one_apply, Prod.mk.injEq, and_comm, eq_comm]

theorem trace_action_one (P : Super T T) :
    (act P 1).trace = (realigned P).trace := by
  have he := uncouple_one (realigned P)
  rw [uncouple_realigned] at he
  rw [he, traceLast_trace]

theorem trace_bend_one (P : Super T T) : (act (shuffle P) 1).trace = P.trace := by
  rw [trace_action_one]
  rfl

theorem traceDual_action_one (P : Super T T) :
    (act (traceDual P) 1).trace = (act P 1).trace := by
  rw [trace_action_one, trace_action_one, traceDual, realigned_uncouple, reverse_trace]

theorem realigned_shuffle (P : Super T T) :
    realigned (shuffle P) = realigned P * realigned (1 : Super T T) := by
  ext i j
  have he (x y : T × T) : realigned (1 : Super T T) x y = if x = y.swap then 1 else 0 := by
    rw [exchange_entry]
    simp [Prod.swap_eq_iff_eq_swap]
  rw [mul_apply]
  simp only [he, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

def traceLetter (P : Super T T) : Super T T :=
  let L := (Fintype.card T : ℂ) • shuffle P
  L * traceDual L

omit [DecidableEq T] in
theorem traceLetter_trace {P : Super T T} (hp : P * P = P) :
    (traceLetter P).trace = (Fintype.card T : ℂ) * (Fintype.card T * P.trace) := by
  simp only [traceLetter, traceDual_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul,
    smul_eq_mul, trace_bent_product, hp]

theorem traceLetter_scalar [Nonempty T] : traceLetter (scalarLine T) = 1 := by
  simp only [traceLetter, shuffle_scalarLine, traceDual_one, Matrix.one_mul]

end
end Holant.Measurement
