import Holant.PowerMaps

/-! # Vertexwise products before and after the projections -/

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
variable (n : LabelsFor k Γ (before g t S) G) (p : lineCover g t S G)
    {x : State (oldInput q t Q) G}
    {y : State (newInput g t Q) (portList (J ⊕ J) G)}

abbrev coords (Q : U → Port) (G : X → Ports (M ⊕ U)) (i : X) :=
  Tied.arrangeSlots (C := fun j => CopiesAt (J ⊕ J) ((G i).edge j))
    (U := rowSpace (oldInput q t Q) G i)
    (D := rowSpace (newInput g t Q) (portList (J ⊕ J) G) i)
    (fun j => groupedInput g t Q ((G i).edge j))

def CopiedRows (x : State (oldInput q t Q) G)
    (y : State (newInput g t Q) (portList (J ⊕ J) G)) :=
  ∀ i w, tensor y i (coords g t Q G i w) = ∏ j, tensor x i (w j)

abbrev sourceData (x : State (oldInput q t Q) G) := n.expose (push (oldOps g t D) x)

theorem source_entry (x : State (oldInput q t Q) G) (i : X) (b : (n.node i).label.ι) :
    row (before g t S) n.node (sourceData g t D n x) i b =
      across (fun j => oldMap g t D ((G i).edge j) ((n.node i).sector b j) ((G i).sign j)) *ᵥ
        tensor x i := by
  rw [sourceData,n.exposed_row,tensor_push,mulVec_mulVec,across_mul]
  rfl

theorem resolved_entry (y : State (newInput g t Q) (portList (J ⊕ J) G))
    (i : X) (b : (n.node i).label.ι) :
    row (Tied.Grouped.wires (J ⊕ J) (before g t S)) (Tied.Grouped.nodes (J ⊕ J) n.node)
      (merged g t n p (alignedData g t D p y)) i b =
      across (fun j : (portList (J ⊕ J) G i).I =>
        newMap g t D ((portList (J ⊕ J) G i).edge j)
          (pick (before g t S) ((G i).edge j.1) j.2 ((n.node i).sector b j.1))
          ((G i).sign j.1)) *ᵥ tensor y i := by
  rw [merged,alignedData,Refinement.merge,p.restore,Refinement.extracted,
    tensor_push,mulVec_mulVec,across_mul]
  rfl

end Holant.Layout.Network.Faces
