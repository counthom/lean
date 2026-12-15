import Holant.GraphMeasure

/-!
# Numerical leaves of the graph recursion

The leaf expression sums only over consistent active assignments.
Every summand is a product of the word scalars and the traces of the
active walks. Its equality with the scalar follows from the minimum
and the stability data, without storing that scalar as an input.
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
open Network.Analysis

structure WalkSum (k : Subfield ℂ) (Γ : Menu) (D : Diagram X) where
  sectors : ∀ e, Layout.Sectors (D.W e).ι
  residual : ∀ e, ResidualData k Γ (D.W e).wire (sectors e)
  display : D.labels k Γ sectors
  target : Data (D.EdgesOf sectors) display.node
  minimum : Minimum k ⊤ Γ (D.EdgesOf sectors) display.node (display.expose D.state) target
  regular : Network.Regular target
  n : ℕ
  stable : (⟨k,Γ,display.expose D.state,minimum,regular,D.closed⟩ :
    Analysis ⊤ (D.EdgesOf sectors) display.node target).Stable n

namespace WalkSum
variable (w : WalkSum k Γ D)

theorem support_of_full (h : FullCuts D.state) : Network.Supported w.target :=
  w.minimum.full (w.display.returns h)

def eval :=
  ∑ t : Valid (R := D.EdgesOf w.sectors) (N := w.display.node) D.closed w.target,
    formula w.stable t

theorem correct : w.eval = D.scalar := by
  apply Eq.trans _ (w.display.total D.state)
  have f := w.minimum.sum D.closed (fun _ => 1)
  simp only [one_mul] at f
  apply Eq.trans _ f.symm
  exact Finset.sum_congr rfl fun t _ => (formula_eq w.stable t).symm

theorem of_walks (h : WalkEvaluation k Γ D.closed D.state) : Nonempty (WalkSum k Γ D) := by
  obtain ⟨s,r,d,y,m,g,_,n,t,_⟩ := h
  exact ⟨s,r,d,y,m,g.regular,n,t⟩

end WalkSum

variable {T : Diagram X}

theorem ForkStep.value (h : ForkStep k Γ ps D T) : T.scalar = D.scalar := by
  obtain ⟨_,_,_,_,s,_,_,_,_,_,l,_,_,rfl⟩ := h
  exact Strand.expand_value s D.G l D.closed D.state

theorem CompressionStep.value (h : CompressionStep k Γ ps D T) : T.scalar = D.scalar := by
  obtain ⟨V,J,L,g,rfl,_⟩ := h
  exact g.value

end Diagram
end Holant.Tower
