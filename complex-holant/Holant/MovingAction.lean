import Holant.MovingFrames

/-! # The moving coordinates give one change on the smaller graph -/

open Matrix
noncomputable section
namespace Holant.Layout.Compression
open Classical Replica Residual Network

variable {E X : Type} [Fintype E] [Fintype X] {W V : E → Tower.Port} {G : X → Ports E}
    {k : Subfield ℂ} {Γ Δ : Menu} {x y : State W G}
variable {J F : Rect W V} {L : Rect V W} {P Q : Rect W W} {c : Closed G}

def moving (F : Rect W V) (P : Rect W W) : Ops V W :=
  both (fun e => P e * F e) (fun e => fromFrame (F e) (P e))

theorem at_target (h : Supports c y F) (a : ∀ e, Aligned (Q e) (F e)) :
    push (moving F Q) y = project F y := by
  calc push (moving F Q) y = push (moving F Q) (push (liftFrames F) (project F y)) :=
        congrArg _ h.expand.symm
       _ = project F y := by
        rw [push_after]
        have g : (fun e s => moving F Q e s * liftFrames F e s) =
            (fun e _ => (1 : Sq (V e).ι)) := by
          funext e s
          cases s
          · exact (a e).adjoint
          exact (a e).inverse
        rw [g,push_id]

theorem realize {U T : Rect V V} (h : ∀ e, T e * U e = 1) :
    ∃ g : Change, (∀ e, g.matrix (tag V e) = U e) ∧
      ∀ e, g.matrix (tag V e).dual = (T e)ᵀ := by
  obtain ⟨g,f,r⟩ := assign_matrices (W := localType (edges V))
    (fun z => U z.1) (fun z => T z.1) (fun z => h z.1)
  exact ⟨g,fun e => f ⟨e,()⟩,fun e => r ⟨e,()⟩⟩

theorem on_orbit (x : State W G) (g : Change)
    (u : ∀ e, P e = g.matrix (tag W e) * (J e * L e) * (g.matrix (tag W e).dual)ᵀ)
    (r : ∀ e, IsUnit (restrictGate (F e) (P e))) :
    ∃ f, actOn (wires V G) (push (both J L) x) f =
      push (moving F P) (actOn (wires W G) x g) := by
  choose U T ht hu hv using fun e => moving_change (g.cancel (tag W e)) (u e) (r e)
  obtain ⟨f,hm,hn⟩ := realize (V := V) ht
  have he (e : E) (s : Bool) : f.matrix ((tag V e).side s) * both J L e s =
      moving F P e s * g.matrix ((tag W e).side s) := by
    cases s
    · rw [Bundle.side_f,hn]
      exact (hv e).symm
    rw [Bundle.side_t,hm]
    exact (hu e).symm
  refine ⟨f,state_ext fun i => ?_⟩
  rw [site_move,tensor_push,tensor_push,site_move,mulVec_mulVec,mulVec_mulVec,across_mul,across_mul]
  exact congrArg (fun A => across A *ᵥ tensor x i) (funext fun j => he ((G i).edge j) ((G i).sign j))

end Holant.Layout.Compression
