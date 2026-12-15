import Holant.JointPair

/-! # Every passing assignment gives an ordinary physical child -/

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

structure NextPorts (ps : List Port) (ls : List LineType) : Prop where
  ready : ∀ i, Prepared k Γ (S i).port (S i).sectors (f i)
  allowed : ∀ i j, Tower.port (f i j) ∈ ps ∨ Tower.port (f i j) ∈ ls.map LineType.port
  recorded : ∀ i, Recorded k Γ ls (otherBank g t i)

namespace PairGraph
variable {g t a f} (z : PairGraph g t a c x m)

structure Child (r : PowerTable g t c x) (b : Sections S) (f : FramesAt S)
    (ps : List Port) (ls : List LineType) where
  graph : Diagram X
  input : Diagram.Input k Γ ps ls graph
  value : pieceValue g t r.old a b x = graph.scalar / z.divisor
  growth : Diagram.Growth 2 (z.unrecorded b f) graph
  recording : narrowRecording (q := physicalAt g) (assigned g) (chosen g) (groupedAt g t a)
    (identityOps S) b (fun i => f i (b i)) (c.collect z.plan.group) z.state graph

theorem child [IsAlgClosed k] [ConjField k] (hg : Γ.over k) (hq : NoQ k Γ)
    (r : PowerTable g t c x) (w : NextPorts g t f ps ls)
    (nz : r.test a b ≠ 0) : Nonempty (z.Child r b f ps ls) := by
  have v := identity_usable (fun i => (w.ready i).residual)
  obtain ⟨B,h,e,d,o⟩ :=
    recorded_child (q := physicalAt g) (assigned g) (chosen g) (groupedAt g t a)
      (identityOps S) b z.plan.same r.labels (Sheets.closed _ c) (fun i => f i (b i))
      (c.collect z.plan.group) r.old c hg hq z.plan.cycles (r.copied.entry g t) z.paired v
      r.available r.ordinary (pickable b _ f w.ready v) z.available
      (ps := ps) (ls := ls) (fun i => w.allowed i _) w.recorded ((r.passes a b).mp nz)
  exact ⟨B,h,e,d,o⟩

namespace Child
variable {z b} {r : PowerTable g t c x} (d : z.Child r b f ps ls)

theorem edges : Fintype.card d.graph.E ≤ 2 * Fintype.card (M ⊕ U) := d.growth.1

theorem arity (h : Fusion.Degree G m) (i : X) :
    d.graph.arity i ≤ 2 * (Pairs.capacity (Sorts g) m * m) :=
  (d.growth.2 i).trans (Nat.mul_le_mul_left 2 (h.collect z.plan.small i))

end Child
end PairGraph
end Holant.Layout.Network.Faces
