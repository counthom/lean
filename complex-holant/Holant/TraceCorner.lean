import Holant.TraceLocalUnit

/-! # Inverses and traces in a matrix corner -/

open Matrix
open scoped Pointwise
noncomputable section
namespace Holant.Visibility
open Classical Module
variable {A : Type} [Fintype A] [DecidableEq A] {C : Context A} {e s t m n : Sq A}

structure Corner (C : Context A) (e m : Sq A) : Prop where
  mem : m ∈ C.S
  left : e*m = m
  right : m*e = m

theorem Corner.mul (h : Corner C e m) (k : Corner C e n) : Corner C e (m*n) :=
  ⟨C.mul h.mem k.mem,by rw [← mul_assoc,h.left],by rw [mul_assoc,k.right]⟩

theorem Corner.inverse (h : Corner C e m) (i : IsIdempotentElem e) (l : e.rank ≤ m.rank) :
    ∃ n, Corner C e n ∧ n*m = e ∧ m*n = e := by
  obtain ⟨J,L,b,p⟩ := Replica.split_projection i
  have u := sandwich_unit J L m (by rw [b,h.left,h.right,Fintype.card_fin]; exact l)
  let M := L*m*J
  have d : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp u
  have r : J*M*L = m := by
    calc J*M*L = J*L*m*(J*L) := by unfold M; simp only [Matrix.mul_assoc]
         _ = m := by rw [b,h.left,h.right]
  have z : J*M*L ∈ C.S := r.symm ▸ h.mem
  refine ⟨_,⟨Context.support p u z,?_,?_⟩,?_,?_⟩
  · refine (congrArg (· * (J*M⁻¹*L)) b.symm).trans ?_
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc J L J,p,Matrix.mul_one]
  · refine (congrArg ((J*M⁻¹*L) * ·) b.symm).trans ?_
    rw [← Matrix.mul_assoc,Matrix.mul_assoc _ L J,p,Matrix.mul_one]
  · change J*M⁻¹*L*m = e
    rw [← r,← Matrix.mul_assoc _ (J*M) L,← Matrix.mul_assoc _ J M,
      Matrix.mul_assoc _ L J,p,Matrix.mul_one,Matrix.mul_assoc J,
      Matrix.nonsing_inv_mul _ d,Matrix.mul_one,b]
  · change m*(J*M⁻¹*L) = e
    rw [← r,← Matrix.mul_assoc _ (J*M⁻¹) L,← Matrix.mul_assoc _ J M⁻¹,
      Matrix.mul_assoc _ L J,p,Matrix.mul_one,Matrix.mul_assoc J,
      Matrix.mul_nonsing_inv _ d,Matrix.mul_one,b]

/-- Inserting a corner element between a column and the inverse of its
overlap with a row preserves the original trace. -/
theorem Corner.insert_trace (h : Corner C e m) (k : Corner C e n)
    (r : e*s*t*e*n = e) : (t*n*m*s).trace = m.trace := by
  have u : (s*t*n*m).trace = m.trace := by
    calc
      (s*t*n*m).trace = (s*t*e*n*m*e).trace := by
        rw [Matrix.mul_assoc _ e n,k.left,Matrix.mul_assoc _ m e,h.right]
      _ = (e*(s*t*e*n*m)).trace := trace_mul_comm _ _
      _ = m.trace := by simp only [← Matrix.mul_assoc,r,h.left]
  rw [trace_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc]
  exact u

end Holant.Visibility
