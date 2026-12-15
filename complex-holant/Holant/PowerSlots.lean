import Holant.PowerGrid

/-! # The physical coordinates of the grouped input -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Compression Tower Measurement Measurement.Device
open Refinement
variable {Γ : Menu} {k : Subfield ℂ} {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {v : J → J ⊕ J → ℤ}
    {M I U X : Type} [Fintype M] [Fintype U] [Fintype X] {q : I → Port}
    (g : ∀ j, Device k Γ (q j).wire v) (t : M → I)
    {Q : U → Port} {S : U → Edge} {G : X → Ports (M ⊕ U)}
open Compression.Sheets Tied.Grouped
variable (D : Ops (physicalTypes S) Q)

abbrev oldInput (q : I → Port) (t : M → I) (Q : U → Port) := ports (portAt q t) Q
abbrev newInput (Q : U → Port) := ports (packed g t) (layers (J ⊕ J) Q)

def oldOps (D : Ops (physicalTypes S) Q) :
    Ops (physicalTypes (before g t S)) (oldInput q t Q)
  | .inl i,_ => (1 : Sq (q (t i)).ι)
  | .inr i,b => D i b

abbrev newOps (D : Ops (physicalTypes S) Q) :
    Ops (physicalTypes (after g t S)) (newInput g t Q) :=
  ops (equalOp g t) (copiedOps (J ⊕ J) D)

def oldMap (e : M ⊕ U) (s : (before g t S e).sectors.I) (b : Bool) :=
  sectorRead (before g t S e).sectors s b * oldOps g t D e b

def newMap (e : M ⊕ (J ⊕ J) × U)
    (s : (Tied.Grouped.wires (J ⊕ J) (before g t S) e).sectors.I) (b : Bool) :=
  (blocks g t S e s).take b * newOps g t D e b

def groupedInput (Q : U → Port) : (e : M ⊕ U) →
    (J ⊕ J → (oldInput q t Q e).ι) ≃
      (∀ j : CopiesAt (J ⊕ J) e, (newInput g t Q (Sheets.edge e j)).ι)
  | .inl i => (doubles (g (t i)).e).symm.trans
      ⟨fun x _ => x,fun f => f (),fun _ => rfl,fun _ => funext (fun z => by cases z; rfl)⟩
  | .inr _ => Equiv.refl _

end Holant.Layout.Network.Faces
