import Holant.SlotSupport

/-!
# Changing the coordinates at all input edges

A positive incidence reads through the left inverse. A negative
incidence reads through the transpose of the injection.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Compression
open Classical Replica Residual Network

variable {E X : Type} [Fintype E] [Fintype X] {W V : E → Tower.Port} {G : X → Ports E}
    {k : Subfield ℂ} {Γ Δ : Menu} {x y : State W G}

abbrev Rect (V W : E → Tower.Port) := ∀ e, Matrix (V e).ι (W e).ι ℂ
abbrev Ops (V W : E → Tower.Port) := ∀ e, Bool → Matrix (V e).ι (W e).ι ℂ

def both (J : Rect W V) (L : Rect V W) : Ops V W :=
  fun e s => if s then L e else (J e)ᵀ

def liftFrames (F : Rect W V) : Ops W V :=
  fun e s => if s then F e else bar (F e)

abbrev atPorts (D : Ops V W) (G : X → Ports E) (i : X) (j : (G i).I) :=
  D ((G i).edge j) ((G i).sign j)

def push (D : Ops V W) (x : State W G) : State V G :=
  pack V G (fun i => across (atPorts D G i) *ᵥ tensor x i)

theorem tensor_push (D : Ops V W) (x : State W G) (i : X) :
    tensor (push D x) i = across (atPorts D G i) *ᵥ tensor x i :=
  congrFun (tensor_pack _) i

theorem state_ext {x y : State W G} (h : ∀ i, tensor x i = tensor y i) : x = y := by
  rw [← pack_tensor x,← pack_tensor y,funext h]

theorem push_after {U : E → Tower.Port} (A : Ops U V) (B : Ops V W) (x : State W G) :
    push A (push B x) = push (fun e s => A e s * B e s) x := by
  apply state_ext
  intro i
  rw [tensor_push,tensor_push,tensor_push,mulVec_mulVec,across_mul]

theorem push_id (x : State W G) : push (V := W) (fun _ _ => 1) x = x := by
  apply state_ext
  intro i
  rw [tensor_push]
  exact (congrArg (· *ᵥ tensor x i) across_one).trans (one_mulVec _)

def project (F : Rect W V) (y : State W G) : State V G :=
  push (fun e s => (liftFrames F e s)ᴴ) y

theorem tensor_project (F : Rect W V) (y : State W G) (i : X) :
    tensor (project F y) i = (across (atPorts (liftFrames F) G i))ᴴ *ᵥ tensor y i := by
  rw [project,tensor_push,across_adjoint]

omit [Fintype E] in
theorem lift_frame {F : Rect W V} (h : ∀ e, Frame (F e)) (e : E) (s : Bool) :
    Frame (liftFrames F e s) := by
  cases s
  · exact (h e).conjugate
  exact h e

end Holant.Layout.Compression
