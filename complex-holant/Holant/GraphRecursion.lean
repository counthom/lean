import Holant.GraphCalculationDepth

/-!
# Termination and correctness on arbitrary graphs over the fixed list

No fullness assumption is made on the descendants of a measurement.
Every branch first returns to the fixed list by simultaneous
compression. The overall height may depend on the input graph.
-/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica Layout Layout.Compression Layout.Network

variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q r : Port}
    {ps qs rs xs ys : List Port} {ls ms : List LineType}
    {X : Type} [Fintype X]

namespace Diagram
variable {D : Diagram X}
open Measurement Compression.Fusion
variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {v : J → J ⊕ J → ℤ}
    {d : Device k Γ p.wire v}
variable {P : Policy k Γ v ps} {full : Bool}

def ValidInput (k : Subfield ℂ) (Γ : Menu) (ps : List Port) (full : Bool) (D : Diagram X) :=
  if full then Input k Γ ps [] D else SupportedOn k Γ ps D

variable [IsAlgClosed k] [ConjField k]

theorem calculate (P : Policy k Γ v ps) (full : Bool) (D : Diagram X)
    (h : ValidInput k Γ ps full D) : Nonempty (Calculation P full D) := by
  cases hb : full with
  | false =>
    rw [hb] at h
    change SupportedOn k Γ ps D at h
    rcases h.restart P.ops with ⟨z,_⟩|⟨T,g,u,_⟩
    · exact ⟨.zero h z⟩
    have lt := allowance_start g
    obtain ⟨t⟩ := calculate P true T u
    exact ⟨.compress h g t⟩
  | true =>
    rw [hb] at h
    change Input k Γ ps [] D at h
    by_cases w : ∀ i, ResidualWire k Γ (D.W i).wire
    · have l := h.finish P.ops.over P.ops.noQ w
      exact ⟨.walks h (WalkSum.of_walks (D := D) l).some⟩
    push Not at w
    obtain ⟨i,u⟩ := w
    have m := (h.all i).1
    have hit : ∃ j, D.W j = D.W i := ⟨i,rfl⟩
    cases z : P.use (D.W i) m with
    | residual r => exact (u r).elim
    | split f =>
      obtain ⟨_,a,_,_,b⟩ := f.step h P.ops.closed.ready hit
      have lt := allowance_step b true
      obtain ⟨t⟩ := calculate P true (f.apply D) a
      exact ⟨.split h m f z hit t⟩
    | measure d l a =>
      obtain ⟨s⟩ := h.supported.measure P.ops.closed.ready hit l a
      refine ⟨.measure h m s z (fun b j => ?_)⟩
      have lt := allowance_step (s.decrease b j) false
      exact (calculate P false (s.branch b j) (s.supported b j)).some
termination_by allowance full D
decreasing_by all_goals simpa only [hb] using lt

theorem SupportedOn.calculate (P : Policy k Γ v ps) (h : SupportedOn k Γ ps D)
    {n : ℕ} (size : ∀ p ∈ ps, p.size ≤ n) :
    ∃ t : Calculation P false D, t.eval = D.scalar ∧
      t.height ≤ 2 * (Fintype.card D.E * 3 ^ n) + 1 := by
  obtain ⟨t⟩ := Diagram.calculate P false D h
  exact ⟨t,t.correct,t.bound.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (h.bound size)) 1)⟩

end Diagram
end Holant.Tower
