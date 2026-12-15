import Holant.GraphRecursion

/-!
# Calculation trees for the original unsigned instances

The opening consists of a simultaneous limit and compression of the
original graph. The rest of the computation uses one fixed menu.
No leaf is allowed to read the value of its input graph.
-/

open Matrix
noncomputable section
namespace Holant
open Classical Layout Layout.Compression Replica Tower

variable {I X E : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    [Fintype X] [Fintype E] {F : Finset (Signature I)} {k : Subfield ℂ}
    {Γ Δ : Menu} {ps qs : List Tower.Port} {ms : List LineType} {n m : ℕ}
open Measurement
variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {v : J → J ⊕ J → ℤ}
    {P : Policy k Γ v ps}

namespace Instance
variable {H : Instance F X E}

inductive Tree (P : Policy k Γ v ps) (H : Instance F X E) : Type 1
  | zero (y : State (types (I := I)) H.ports) (l : Compression.Limit H.state y)
      (a : Compression.Available k Γ y) (z : ZeroMinimum y) : Tree P H
  | run (y : State (types (I := I)) H.ports) (l : Compression.Limit H.state y)
      (a : Compression.Available k Γ y)
      {V : E → Tower.Port} {J : Rect types V} {L : Rect V types}
      (g : Compressed k Γ ps y V J L)
      (next : Diagram.Calculation P true ((H.diagram y).converted V J L)) : Tree P H

namespace Tree

def eval : Tree P H → ℂ
  | .zero _ _ _ _ => 0
  | .run _ _ _ _ next => next.eval

def height : Tree P H → ℕ
  | .zero _ _ _ _ => 0
  | .run _ _ _ _ next => next.height + 1

theorem correct (t : Tree P H) : t.eval = H.value := by
  cases t with
  | zero y l _ z =>
    exact (z.value H.closed).symm.trans ((l.value H.closed).trans H.value_eq)
  | run y l _ g t =>
    exact t.correct.trans (g.value.trans ((l.value H.closed).trans H.value_eq))

theorem bound (t : Tree P H) (s : ∀ p ∈ ps, p.size ≤ Fintype.card I) :
    t.height ≤ 2 * (Fintype.card E * 3 ^ Fintype.card I) + 1 := by
  cases t with
  | zero => exact Nat.zero_le _
  | @run y l a V J L g u =>
    let T := (H.diagram y).converted V J L
    have h : Diagram.SupportedOn k Γ ps T := ⟨g.available,g.types⟩
    exact Nat.add_le_add_right (u.bound.trans (Nat.mul_le_mul_left 2 (h.bound s))) 1

end Tree

theorem Start.tree [IsAlgClosed k] [ConjField k] (h : H.Start k Γ qs)
    (P : Policy k Γ v ps) (s : qs ⊆ ps) : Nonempty (Tree P H) := by
  obtain ⟨y,l,a,_,z|⟨V,J,L,g⟩⟩ := h
  · exact ⟨.zero y l a z⟩
  let T := (H.diagram y).converted V J L
  have t : ∀ e, V e ∈ ps := fun e => s (g.types e)
  have f : Diagram.Input k Γ ps [] T := Diagram.Input.initial g.available t g.full
  have b : Compressed k Γ ps y V J L := {g with types := t}
  exact ⟨.run y l a b (Diagram.calculate P true T f).some⟩

end Instance
end Holant
