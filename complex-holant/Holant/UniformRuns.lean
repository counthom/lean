import Holant.UniformBranch
import Holant.UniformFork

/-!
# Execution certificates for a single uniform program

Every recursive call uses the prescribed suffix. A measurement has
one support graph and one value child per passing joint assignment.
-/

open Matrix
noncomputable section
namespace Holant.Tower.UniformProgram
open Classical Replica Measurement Layout Reversed Layout.Compression Layout.Network

inductive Runs (k : Subfield ℂ) {X : Type} [Fintype X] [DecidableEq X] :
    {Γ : Menu} → {ps : List Port} → {ls : List LineType} → {d : ℕ} →
    (p : UniformProgram k Γ ps ls d) → Diagram X → ℕ → Diagram.Expansion k p.finish X → Type 1
  | leaf {Γ Δ ps ls ms} (stage : Stage k Γ Δ ls ms) (endPoint : Terminal k Δ ps ms)
      {D : Diagram X} {m : ℕ} {u : Diagram.Expansion k Δ X}
      (h : Diagram.Input k Γ ps ls D) (degree : ∀ i, D.arity i ≤ m)
      (y : State D.W D.G) (t : Compression.Limit D.state y)
      (g : Diagram.Input k Δ ps ms (D.move y)) (w : Diagram.Expansion.End k Δ (D.move y) (endPoint.cuts g) u) :
      Runs k (.leaf stage endPoint) D m u
  | split {Γ Δ xs ys ls ms d} {p q r : Port}
      (stage : Stage k Γ Δ ls ms) (left : q.size < p.size) (right : r.size < p.size)
      (fork : Fork k Δ p q r) (next : UniformProgram k Δ (xs ++ q :: r :: ys) ms d)
      {D : Diagram X} {m : ℕ} {u : Diagram.Expansion k next.finish X}
      (h : Diagram.Input k Γ (xs ++ p :: ys) ls D) (degree : ∀ i, D.arity i ≤ m)
      (y : State D.W D.G) (t : Compression.Limit D.state y)
      (g : Diagram.Input k Δ (xs ++ p :: ys) ms (D.move y))
      (z : ∀ e, Strand.System (D.W e)) (chosen : z = fork.strands (D.move y))
      (legal : ∀ e, (z e).Legal k Δ)
      (growth : Diagram.Growth 2 D ((D.move y).divide z))
      (call : Runs k next ((D.move y).divide z) (2 * m) u) :
      Runs k (.split stage left right fork next) D m u
  | measure {Γ Δ ps rs qs ls ms ns d b N} [Nonempty (Index (2 * N))]
      {v : Index (2 * N) → Index (2 * N) ⊕ Index (2 * N) → ℤ}
      (stage : Stage k Γ Δ ls ms) (positive : 0 < N)
      (length : Fintype.card (Index (2 * N) ⊕ Index (2 * N)) = 16 * N)
      (code : IntegerRows (2 * N) v) (batch : Schedule k Δ v ps rs qs (b+1))
      (bound : weight qs + (b+1) ≤ weight ps)
      (inventory : batch.Inventory ms ns)
      (next : UniformProgram k Δ qs ns d)
      {D : Diagram X} {m : ℕ}
      (h : Diagram.Input k Γ ps ls D) (degree : ∀ i, D.arity i ≤ m)
      (y : State D.W D.G) (t : Compression.Limit D.state y)
      (g : Diagram.Input k Δ ps ms (D.move y))
      (a : batch.Placement ms (D.move y) ns) (selected : a = inventory.place g) (r : a.Step m)
      (f : r.TracePassed → Diagram.Expansion k next.finish X)
      (calls : ∀ i, Runs k next (r.child (r.traceIndex i))
        (2 * (Network.Faces.Pairs.capacity batch.Kind m * m)) (f i)) :
      Runs k (.measure stage positive length code batch bound inventory next) D m
        (Diagram.Expansion.join (r.amount ∘ r.traceIndex) f)

end Holant.Tower.UniformProgram
