import Holant.PowerRows

/-!
# Recombining all line outcomes gives the mixed grouping

This identity holds separately for each local choice of the old sectors,
before matching the ends of any edge.
-/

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

theorem stack_identity (h : CopiedRows g t x y) :
    merged g t n p (alignedData g t D p y) =
      stack (J ⊕ J) (sourceData g t D n x) := by
  obtain ⟨r,a⟩ := Tied.Grouped.tags (J ⊕ J) (before g t S)
  apply Refinement.all_rows
  intro i b
  let L := letter (before g t S) n.node i b
  let e := (Tied.arrange (J ⊕ J) L).trans (shape (N := n.node) a i b).grid
  funext w
  obtain ⟨z,rfl⟩ := e.surjective w
  rw [resolved_entry,Tied.Grouped.rows a,Tied.Shape.lift,Function.comp_apply]
  unfold e
  rw [Equiv.trans_apply,Equiv.symm_apply_apply,Tied.repeatOn,Equiv.symm_apply_apply,source_entry]
  exact Tied.product_change
    (C := fun j => CopiesAt (J ⊕ J) ((G i).edge j))
    (U := rowSpace (oldInput q t Q) G i) (V := L)
    (D := rowSpace (newInput g t Q) (portList (J ⊕ J) G) i)
    (W := letter (Tied.Grouped.wires (J ⊕ J) (before g t S))
      (Tied.Grouped.nodes (J ⊕ J) n.node) i b)
    (fun j => groupedInput g t Q ((G i).edge j))
    (fun j => split (J ⊕ J) (before g t S) ((G i).edge j) ((n.node i).sector b j))
    (fun j => oldMap g t D ((G i).edge j) ((n.node i).sector b j) ((G i).sign j))
    (fun j => newMap g t D ((portList (J ⊕ J) G i).edge j)
      (pick (before g t S) ((G i).edge j.1) j.2 ((n.node i).sector b j.1))
      ((G i).sign j.1))
    (fun j => map_product g t D ((G i).edge j) ((n.node i).sector b j) ((G i).sign j))
    (u := tensor x i) (v := tensor y i) (h i) z

theorem grouped_cuts (h : CopiedRows g t x y)
    (c : RetainedCuts (sourceData g t D n x)) :
    OrdinaryCuts (alignedData g t D p y) :=
  support_cuts g t n p c (stack_identity g t D n p h)

end Holant.Layout.Network.Faces
