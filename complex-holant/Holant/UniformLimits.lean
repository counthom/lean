import Holant.UniformIntermediate
import Holant.UniformRuns

/-! # Bounds for every graph in a run, including its auxiliary calculations -/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement Layout Reversed
variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q : Port}
    {ps qs rs xs ys : List Port} {ls ms ns : List LineType} {d : ℕ}
open Compression Network Network.Faces

namespace UniformProgram

def edgeFactor : {Γ : Menu} → {ps : List Port} → {ls : List LineType} → {d : ℕ} →
    UniformProgram k Γ ps ls d → ℕ
  | _,_,_,_, .leaf _ _ => 1
  | _,_,_,_, .split _ _ _ _ r => max 1 (r.edgeFactor * 2)
  | _,_,_,_, @UniformProgram.measure _ _ _ _ _ _ _ _ _ _ _ N _ _ _ _ _ _ _ _ _ r =>
      max 1 (max (16 * N) (r.edgeFactor * 2))

def maxArity : {Γ : Menu} → {ps : List Port} → {ls : List LineType} → {d : ℕ} →
    UniformProgram k Γ ps ls d → ℕ → ℕ
  | _,_,_,_, .leaf _ _, m => m
  | _,_,_,_, .split _ _ _ _ r, m => max m (r.maxArity (2*m))
  | _,_,_,_, @UniformProgram.measure _ _ _ _ _ _ _ _ _ _ _ N _ _ _ _ _ _ s _ _ r, m =>
      let a := Pairs.capacity s.Kind m * m
      max m (max (16 * N * m) (max a (r.maxArity (2 * a))))

variable {X : Type} [Fintype X] [DecidableEq X] {D : Diagram X} {m : ℕ}
    {p : UniformProgram k Γ ps ls d} {u : Diagram.Expansion k p.finish X}

def Runs.Every (r : Runs k p D m u) (P : Diagram X → Prop) : Prop := by
  induction r with
  | @leaf _ _ _ _ _ s e D _ _ h a y t g w =>
    exact P D ∧ P (D.move y)
  | @split _ _ _ _ _ _ _ _ _ _ s l r f next D _ _ h a y t g z chosen legal growth call ih =>
    exact P D ∧ P (D.move y) ∧ ih
  | @measure _ _ _ _ _ _ _ _ _ _ _ _ _ s positive len code batch bound inventory next D _ h a y t g v chosen r f calls ih =>
    exact P D ∧ P (D.move y) ∧ Schedule.Placement.intermediate r P ∧ ∀ i, ih i

end UniformProgram
end Holant.Tower
