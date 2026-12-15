import Holant.ExposedLeaf
import Holant.GraphPassage

/-!
# Graphs at a node of the program

The graph has unlabelled vertices. A line port can be carried as an
ordinary physical bundle. At a terminal node its labelled resolution
will be exposed again, with no fullness condition on the lines.
-/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica Layout Layout.Compression Layout.Network

variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q r : Port}
    {ps qs rs xs ys : List Port} {ls ms : List LineType}
    {X : Type} [Fintype X]

structure Diagram (X : Type) [Fintype X] where
  E : Type
  [fe : Fintype E]
  W : E → Port
  G : X → Ports E
  closed : Compression.Closed G
  state : State W G

attribute [instance] Diagram.fe

namespace Diagram

abbrev scalar (D : Diagram X) := closedValue D.state
abbrev arity (D : Diagram X) (i : X) := Fintype.card (D.G i).I

def Full (D : Diagram X) (e : D.E) : Prop :=
  ∀ i j, (D.G i).edge j = e → Returns D.state i j ()

structure Input (k : Subfield ℂ) (Γ : Menu) (ps : List Port) (ls : List LineType)
    (D : Diagram X) : Prop where
  available : Compression.Available k Γ D.state
  types : ∀ e, (D.W e ∈ ps ∧ D.Full e) ∨ D.W e ∈ ls.map LineType.port

variable {D : Diagram X}

theorem Input.initial (h : Compression.Available k Γ D.state) (t : ∀ e, D.W e ∈ ps)
    (f : FullCuts D.state) : Input k Γ ps [] D :=
  ⟨h,fun e => Or.inl ⟨t e,fun i j _ => f i j ()⟩⟩

omit [Fintype X] in
theorem line_ports {v : Values Γ} (h : TransportLines Γ v ls ms) :
    ls.map LineType.port = ms.map LineType.port := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    obtain ⟨u,rfl,_⟩ := h
    rw [List.map_cons,List.map_cons,ih]
    rfl

abbrev move (D : Diagram X) (y : State D.W D.G) : Diagram X :=
  {D with state := y}

theorem Input.stage (h : Input k Γ ps ls D) (s : Stage k Γ Δ ls ms) :
    ∃ y : State D.W D.G, Compression.Limit D.state y ∧
      Input k Δ ps ms (D.move y) ∧ closedValue y = D.scalar := by
  obtain ⟨y,d,t⟩ := h.available.limit s.limit s.names
  refine ⟨y,t,⟨d,fun e => ?_⟩,t.value D.closed⟩
  rcases h.types e with ⟨m,u⟩|m
  · exact Or.inl ⟨m,fun i j r => (u i j r).transport t⟩
  rw [line_ports s.carried] at m
  exact Or.inr m

def Growth (n : ℕ) (D T : Diagram X) :=
  Fintype.card T.E ≤ n * Fintype.card D.E ∧ ∀ i, T.arity i ≤ n * D.arity i

theorem Growth.trans {D T U : Diagram X} {m n} (h : Growth m D T) (g : Growth n T U) :
    Growth (n*m) D U := by
  constructor
  · rw [mul_assoc]
    exact g.1.trans (Nat.mul_le_mul_left n h.1)
  intro i
  rw [mul_assoc]
  exact (g.2 i).trans (Nat.mul_le_mul_left n (h.2 i))

end Diagram
end Holant.Tower
