import Holant.BankPicks

/-! # Closing a physical child with its retained ports already restricted -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Compression Tower Measurement
variable {U : Type} [Fintype U] [DecidableEq U] {S : U → Edge} (b : Sections S)
variable (w : Frames b) {Q : U → Port} (D : Ops (physicalTypes S) Q)
open Measurement.Closing
variable {M X : Type} [Fintype M] [DecidableEq M] [Fintype X] {P : M → Port}
    {A : M → Edge} {G : X → Ports (M ⊕ U)} (c : Compression.Closed G)
    (L : Ops (physicalTypes A) P) (x : State (ports P Q) G)

variable {E Y : Type} [Fintype E] [DecidableEq E] [Fintype Y] {H : Y → Ports E} {W V : E → Port}

theorem close_ops (f : Compression.Closed H) (B : Ops V W) (u : State W H) :
    closedValue (push B u) =
      ∑ v : Ends W, raw u v * ∏ i, ((B i false)ᵀ * B i true) (v (i,false)) (v (i,true)) := by
  rw [pushed_value f,← (toEnds f W).sum_comp]
  refine Finset.sum_congr rfl fun v _ => congrArg (raw u v * ·) ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  change ((B i true)ᵀ * B i false) (coordsAt f (restrictEnds H v) (i,true))
    (coordsAt f (restrictEnds H v) (i,false)) = _
  rw [coords_restrict,← transpose_transpose (B i false),← transpose_mul,transpose_apply,
    transpose_transpose]

include c in
theorem close_selected :
    closedValue (push (ops L (pickOps b w D)) x) =
      close (selected D b x) (fun i => (L i false)ᵀ * L i true) := by
  have g (i) : (pickOps b w D i false)ᵀ * pickOps b w D i true = gates D b i := by
    refine Eq.trans ?_ (congrFun (gates_pin b w D) i)
    exact congrArg (· * pickOps b w D i true) (Matrix.mul_one _).symm
  rw [close_ops c,← (index P Q).sum_comp,Fintype.sum_prod_type,selected,close,
    Matrix.sum_mul,trace_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Matrix.smul_mul,trace_smul,smul_eq_mul,Fintype.sum_prod_type]
  change _ = _ * close (slice x v) (fun i => (L i false)ᵀ * L i true)
  rw [close_expand,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Fintype.prod_sum_type]
  change raw x (patch a z v) *
      ((∏ i, ((L i false)ᵀ * L i true) (z i) (a i)) *
        ∏ i, ((pickOps b w D i false)ᵀ * pickOps b w D i true) (v (i,false)) (v (i,true))) =
    weight D b v * (raw x (patch a z v) * ∏ i, ((L i false)ᵀ * L i true) (z i) (a i))
  simp_rw [g,weight]
  ring

end Holant.Layout.Network.Faces
