import Holant.GraphDispatch

/-! # Cutting the signed edges of an actual graph

The positive coordinate indexes the row of the open tensor.
The inserted matrix is read with the negative coordinate first.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Compression
open Classical Replica Residual Network

variable {E X : Type} [Fintype E] [Fintype X] {W V : E → Tower.Port} {G : X → Ports E}
    {k : Subfield ℂ} {Γ Δ : Menu} {x y : State W G}
open Measurement.Closing Measurement.Device
variable [DecidableEq E]

def endsAt (c : Closed G) (t : Config W G) (s : Bool) : Boundary (physical W) :=
  fun i => coordsAt c t (i,s)

def cutTensor (c : Closed G) (x : State W G) : Open (physical W) :=
  ∑ t : Config W G, Matrix.single (endsAt c t true) (endsAt c t false)
    (∏ i, tensor x i (t i))

theorem cut_close (c : Closed G) (x : State W G) (K : Rect W W) :
    close (cutTensor c x) K =
    ∑ t : Config W G, (∏ i, tensor x i (t i)) *
      ∏ e, K e (coordsAt c t (e,false)) (coordsAt c t (e,true)) := by
  rw [close,cutTensor,Matrix.sum_mul,trace_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, across,ite_and]
  exact Or.inl rfl

theorem cut_push (c : Closed G) (x : State W G) (J : Rect W V) (L : Rect V W) :
    closedValue (push (both J L) x) = close (cutTensor c x) (fun e => J e * L e) := by
  rw [pushed_value c,cut_close]
  simp only [both,ite_true,Bool.false_eq_true,ite_false,← transpose_mul,transpose_apply]

theorem cut_trace (c : Closed G) (x : State W G) :
    (cutTensor c x).trace = closedValue x := by
  have g := cut_push c x (V := W) (fun _ => 1) (fun _ => 1)
  have f : both (W := W) (V := W) (fun _ => 1) (fun _ => 1) = fun _ _ => 1 := by
    funext e s
    simp [both]
  rw [f,push_id,close] at g
  simpa only [Matrix.one_mul,across_one,Matrix.mul_one] using g.symm

end Holant.Layout.Compression
