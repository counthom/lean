import Holant.FaceReplicaSlice
import Holant.BatchWires

/-! # Dummy couplings commute with the retained boundary change -/

open scoped Kronecker
open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Compression Tower Measurement.Closing Measurement.Device
variable {M U X : Type} [Fintype M] [DecidableEq M] [Fintype U] [DecidableEq U] [Fintype X]
    {A : M → Edge} {S : U → Edge} {P : M → Port} {Q : U → Port}
    {G : X → Ports (M ⊕ U)} {k : Subfield ℂ} {Γ : Menu}
    {l : Profile A} {r : Profile S}
variable {Y : Type} [Fintype Y] {H : Y → Ports (M ⊕ U)}
    {x : State (ports P Q) G}

abbrev doubled (P : M → Port) := fun i => Fusion.paired (P i)

def pairedEntry (B : Open (Measurement.Device.physical P)) (x : State (ports P Q) G)
    (y : State (ports (doubled P) Q) H) :=
  ∀ w, slice y w = auxiliary (slice x w) B

omit [DecidableEq M] in
theorem paired_read (D : Ops (physicalTypes S) Q) (r : Profile S)
    {B : Open (Measurement.Device.physical P)} {y : State (ports (doubled P) Q) H}
    (h : pairedEntry B x y) (z : Bounds r) :
    transform D r y z = auxiliary (transform D r x z) B := by
  ext u v
  simp only [transform,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,h _,
    auxiliary,submatrix_apply,kroneckerMap_apply,Finset.sum_mul,mul_assoc]

end Holant.Layout.Network.Faces
