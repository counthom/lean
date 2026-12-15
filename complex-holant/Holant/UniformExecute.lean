import Holant.UniformRuns

/-! # Every legal graph admits a complete execution -/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement Layout Reversed
variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q : Port}
    {ps qs rs xs ys : List Port} {ls ms ns : List LineType} {d : ℕ}
variable {X : Type} [Fintype X] {D : Diagram X} {m n : ℕ}
open Compression Network
open Network.Faces
namespace UniformProgram
variable [DecidableEq X]

theorem execute [IsAlgClosed k] [ConjField k] (p : UniformProgram k Γ ps ls d)
    (D : Diagram X) (h : Diagram.Input k Γ ps ls D) (a : ∀ i, D.arity i ≤ m) :
    ∃ u, Nonempty (Runs k p D m u) := by
  induction p generalizing D m with
  | leaf s t =>
    obtain ⟨y,e,b,_⟩ := h.stage s
    obtain ⟨u,f⟩ := Diagram.Expansion.finish t b
    exact ⟨u,⟨.leaf s t h a y e b f⟩⟩
  | split s l r f next ih =>
    obtain ⟨y,e,v,_⟩ := h.stage s
    obtain ⟨w,g,b⟩ := f.divide v s.lines s.step.reach.over
    obtain ⟨u,⟨o⟩⟩ := ih _ b (m := 2*m) (fun i => (g.2 i).trans (Nat.mul_le_mul_left 2 (a i)))
    exact ⟨u,⟨.split s l r f next h a y e v _ rfl w g o⟩⟩
  | measure s t u code batch bound inventory next ih =>
    obtain ⟨y,e,b,_⟩ := h.stage s
    let p := inventory.place b
    obtain ⟨r⟩ := p.step s.step.reach.over s.free inventory b a
    choose f l using fun i : r.TracePassed =>
      ih _ (r.input (r.traceIndex i)) (Schedule.Placement.child_arity r (r.traceIndex i))
    exact ⟨_,⟨.measure s t u code batch bound inventory next h a y e b p rfl r f
      (fun i => (l i).some)⟩⟩

end UniformProgram
end Holant.Tower
