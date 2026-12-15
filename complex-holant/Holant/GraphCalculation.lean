import Holant.GraphPolicy

/-!
# A finite computation of a graph scalar

The Boolean index records whether full cuts have already been
established. Only the measurement can send a full input back for
compression. The only numerical leaves are zero and sums of walks.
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

inductive Calculation (P : Policy k Γ v ps) : Bool → Diagram X → Type 1
  | zero {D : Diagram X} (h : SupportedOn k Γ ps D) (z : ZeroMinimum D.state) :
      Calculation P false D
  | compress {D T : Diagram X} (h : SupportedOn k Γ ps D) (step : CompressionStep k Γ ps D T)
      (next : Calculation P true T) : Calculation P false D
  | walks {D : Diagram X} (h : Input k Γ ps [] D) (w : WalkSum k Γ D) :
      Calculation P true D
  | split {D : Diagram X} {p : Port} (h : Input k Γ ps [] D) (m : p ∈ ps)
      (f : Division k Γ ps p) (selected : P.use p m = .split f) (used : ∃ i, D.W i = p)
      (next : Calculation P true (f.apply D)) : Calculation P true D
  | measure {D : Diagram X} {p : Port} {d : Device k Γ p.wire v}
      (h : Input k Γ ps [] D) (m : p ∈ ps) (s : MeasuredStep ps D d)
      (selected : P.use p m = .measure d s.large s.installed)
      (next : ∀ b j, Calculation P false (s.branch b j)) : Calculation P true D

namespace Calculation

def eval : {full : Bool} → {D : Diagram X} → Calculation P full D → ℂ
  | _,_,.zero _ _ => 0
  | _,_,.compress _ _ n => n.eval
  | _,_,.walks _ w => w.eval
  | _,_,.split _ _ _ _ _ n => n.eval
  | _,_,.measure _ _ s _ n => ∑ b, (∑ j, (n b j).eval) / s.divisor b

theorem correct (t : Calculation P full D) : t.eval = D.scalar := by
  induction t with
  | @zero D _ z => exact (z.value D.closed).symm
  | compress _ s _ ih => exact ih.trans s.value
  | walks _ w => exact w.correct
  | split h _ f _ u _ ih => exact ih.trans (f.step h P.ops.closed.ready u).2.2.2.1
  | measure _ _ s _ n ih =>
    rw [eval,s.total]
    exact Finset.sum_congr rfl fun b _ => congrArg (· / s.divisor b)
      (Finset.sum_congr rfl fun j _ => ih b j)

end Calculation
end Diagram
end Holant.Tower
