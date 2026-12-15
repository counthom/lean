import Holant.JointTest

/-! # The bounded mixed pairing is shared by all retained assignments -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Compression Tower Measurement Measurement.Device
open Residual.Scaling.Words
variable {Γ : Menu} {k : Subfield ℂ} {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {v : J → J ⊕ J → ℤ}
    {M I : Type} {q : I → Port}
    (g : ∀ j, Device k Γ (q j).wire v) (t : M → I)

variable {U X : Type} [Fintype M] [DecidableEq M] [Fintype U] [DecidableEq U] [Fintype X] {S : U → Edge} 
    {G : X → Ports (M ⊕ U)} {x : State (oldInput q t (physicalTypes S)) G}
    {u : State (newInput g t (physicalTypes S)) (Sheets.portList (J ⊕ J) G)}
    {c : Compression.Closed G} 
variable [Fintype I] [DecidableEq I] [DecidableEq X] (a : Choices g t) (b : Sections S)
    {m : ℕ} {ls : List LineType} {ps : List Port} (f : FramesAt S)
open Measurement.Closing

theorem gate_wire {T : Type} [e : DecidableEq T] {a : Bundle T} (l : Live Γ a) :
    Has k Γ a (1 : Sq T) := by
  cases Subsingleton.elim e (Classical.typeDecidableEq T)
  exact l.wires

include g in
omit [Fintype I] [DecidableEq I] in
theorem on_wire (i : I) : Has k Γ (q i).wire 1 :=
  gate_wire (live_draw ((g i).labels.controlDraw true)).right.left

structure PairGraph (c : Compression.Closed G) (x : State (oldInput q t (physicalTypes S)) G)
    (m : ℕ) where
  plan : Pairs.Plan (groupedAt g t a) c m
  state : State (Pairs.output q t (physicalTypes S)) (collectPorts G plan.group)
  available : Available k Γ state
  law : ∀ i w, tensor state i (restrictEnds (collectPorts G plan.group) w i) =
    Pairs.combine (q := physicalAt g) plan.same x plan.group c i w
  paired : pairedEntry (P := portAt q t) (dummy (ambient q t) plan.perm
    (sizes plan.perm (Device.physical (physicalAt g)) (groupedAt g t a) plan.same)) x state

omit [DecidableEq M] [DecidableEq U] in
theorem pair_graph (c : Compression.Closed G) (h : Available k Γ x) (deg : Fusion.Degree G m) :
    Nonempty (PairGraph g t a c x m) := by
  obtain ⟨p⟩ := Pairs.arrange (groupedAt g t a) c deg
  obtain ⟨z,e,u,w⟩ := p.build (q := physicalAt g) (Q := physicalTypes S)
    h (fun i => on_wire g (t i))
  exact ⟨p,z,e,u,w⟩

namespace PairGraph
variable {g t a} (z : PairGraph g t a c x m)

abbrev divisor := dimensions (fun i => (g (t i)).D (a i)) z.plan.starts

omit [DecidableEq M] [DecidableEq U] in
theorem nonzero : z.divisor ≠ 0 := dimensions_ne _ _

abbrev unrecorded (b : Sections S) (f : FramesAt S) :=
  narrowGraph (q := physicalAt g) (assigned g) (chosen g) (groupedAt g t a)
    (identityOps S) b (fun i => f i (b i)) (c.collect z.plan.group) z.state

end PairGraph
end Holant.Layout.Network.Faces
