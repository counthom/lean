import Holant.PhaseRecovery

/-! # Exact contraction on a split, including matched labels at both ends -/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement Layout Reversed

variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q : Port}
open scoped Kronecker
open Measurement.Closing Residual

structure Fork (k : Subfield ℂ) (Γ : Menu) (p q r : Port) where
  I : Type
  [fi : Fintype I]
  [ni : Nonempty I]
  i : Bundle I
  P : I → Sq q.ι
  Q : I → Sq r.ι
  R : Matrix p.ι (q.ι × r.ι) ℂ
  J : Matrix (q.ι × r.ι) p.ι ℂ
  alpha : Alphabet k Γ i
  left : Exposed k Γ i q.wire P
  right : Exposed k Γ i r.wire Q
  first : Partition P
  second : Partition Q
  pack : HasMap k Γ p.wire (q.wire ⊙ₕ r.wire) R
  unpack : HasMap k Γ (q.wire ⊙ₕ r.wire) p.wire J
  retract : R * J = 1
  image : J * R = ∑ t, P t ⊗ₖ Q t

attribute [instance] Fork.fi Fork.ni

theorem Factorization.fork {r : Port} (h : Factorization k Γ p.wire q.wire r.wire) :
    Nonempty (Fork k Γ p q r) := by
  obtain ⟨I,f,n,i,P,Q,R,J,s,x,y,u,t,b,c,e,g⟩ := h
  exact ⟨⟨I,i,P,Q,R,J,s,x,y,u,t,b,c,e,g⟩⟩

namespace Fork
variable {r : Port} (a : Fork k Γ p q r)

def mark (i : a.I) := a.P i ⊗ₖ a.Q i

theorem aligned (i j : a.I) : a.mark i * a.mark j = if i = j then a.mark i else 0 := by
  rw [mark,mark,← mul_kronecker_mul,a.first.sep,a.second.sep]
  split <;> simp

variable {E : Type} [Fintype E] [DecidableEq E]

def expanded (a : Fork k Γ p q r) (T : Sq (E → p.ι)) : Sq (E → q.ι × r.ι) :=
  across (fun _ => a.J) * T * across (fun _ => a.R)

theorem split_trace (T : Sq (E → p.ι)) : (a.expanded T).trace = T.trace := by
  rw [expanded,trace_mul_comm,← Matrix.mul_assoc,across_mul]
  simp only [a.retract,across_one,Matrix.one_mul]

theorem supported (T : Sq (E → p.ι)) :
    a.expanded T * across (fun _ => ∑ i, a.mark i) = a.expanded T := by
  rw [expanded,Matrix.mul_assoc,across_mul]
  have he : a.R * ∑ i, a.mark i = a.R := by
    change a.R * (∑ i, a.P i ⊗ₖ a.Q i) = _
    rw [← a.image,← Matrix.mul_assoc,a.retract,Matrix.one_mul]
  simp only [he]

theorem mismatch (T : Sq (E → p.ι)) {x y : E → a.I} (e : x ≠ y) :
    term (a.expanded T) (fun _ => a.mark) x y = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp e
  rw [term,close_expand]
  refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => mul_eq_zero_of_right _ ?_
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [a.aligned,ite_eq_right hi]; rfl)

theorem split_sum (T : Sq (E → p.ι)) :
    ∑ x : E → a.I, term (a.expanded T) (fun _ => a.mark) x x = T.trace := by
  have he (x : E → a.I) : term (a.expanded T) (fun _ => a.mark) x x =
      close (a.expanded T) (Closing.choose (fun _ => a.mark) x) := by
    unfold term
    exact congrArg (close _) (funext fun i => (a.aligned (x i) (x i)).trans (ite_eq_left rfl))
  simp_rw [he]
  rw [close_sum,close,a.supported,a.split_trace]

end Fork
end Holant.Tower
