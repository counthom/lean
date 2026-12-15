import Holant.ChosenValue

/-! # The common measured boundary for fixed sectors on the other edges -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Compression Tower Measurement.Closing Measurement.Device
variable {M U X : Type} [Fintype M] [DecidableEq M] [Fintype U] [DecidableEq U] [Fintype X]
    {A : M → Edge} {S : U → Edge} {P : M → Port} {Q : U → Port}
    {G : X → Ports (M ⊕ U)} {k : Subfield ℂ} {Γ : Menu}
    (D : Ops (physicalTypes S) Q) (b : Sections S)

def union (a : Sections A) (b : Sections S) : Sections (edges A S)
  | .inl i => a i
  | .inr i => b i

omit [Fintype M] [DecidableEq M] [Fintype U] [DecidableEq U] in
theorem profile_union (a : Sections A) :
    sameProfile (union a b) = mixed (sameProfile a) (sameProfile b) := by
  funext e
  obtain ⟨i,s⟩ := e
  cases i <;> rfl

def weight (w : Ends Q) := ∏ i, gates D b i (w (i,false)) (w (i,true))

def selected (x : State (ports P Q) G) : Open (Measurement.Device.physical P) :=
  ∑ w : Ends Q, weight D b w • slice x w

variable (p : LabelsFor k Γ (edges A S) G) (c : Compression.Closed G)

include c in
theorem selected_value (L : Ops (physicalTypes A) P) (a : Sections A) (x : State (ports P Q) G) :
    value (p.expose (push (ops L D) x)) (label p (mixed (sameProfile a) (sameProfile b))) =
      close (selected D b x) (gates L a) := by
  rw [← profile_union,through_gates p c,← (index P Q).sum_comp,Fintype.sum_prod_type,
    selected,close,Matrix.sum_mul,trace_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Matrix.smul_mul,trace_smul,smul_eq_mul,Fintype.sum_prod_type]
  change _ = _ * close (slice x w) (gates L a)
  rw [close_expand,Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Fintype.prod_sum_type]
  change raw x (patch u v w) * ((∏ i, gates L a i (v i) (u i)) * weight D b w) =
    weight D b w * (raw x (patch u v w) * ∏ i, gates L a i (v i) (u i))
  ring

end Holant.Layout.Network.Faces
