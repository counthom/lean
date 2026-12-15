import Holant.UniformTerminal
import Holant.JointAmount
import Holant.GraphExpansion

/-! # The common walk expansion for all surviving assignments -/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement Layout Reversed
variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q : Port}
    {ps qs rs xs ys : List Port} {ls ms ns : List LineType} {d : ℕ}
variable {X : Type} [Fintype X] {D : Diagram X} {m n : ℕ}
open Compression Network

namespace Diagram.Expansion
variable {I : Type} [Fintype I] (w : I → ℕ) (f : I → Expansion k Γ X)

def join : Expansion k Γ X where
  Path := Σ i, (f i).Path
  graph z := (f z.1).graph z.2
  leaf z := (f z.1).leaf z.2
  divisor z := (f z.1).divisor z.2 * w z.1

theorem join_value :
    (join w f).value = ∑ i, (f i).value / (w i : ℂ) := by
  unfold value join
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.cast_mul,div_div]

structure Shape (u : Expansion k Γ X) (n m : ℕ) : Prop where
  positive : ∀ i, 0 < u.divisor i
  edges : ∀ i, Fintype.card (u.graph i).E ≤ n
  arity : ∀ i j, (u.graph i).arity j ≤ m

theorem Shape.more {u : Expansion k Γ X} (h : u.Shape n m) {a} (e : n ≤ a) : u.Shape a m :=
  ⟨h.positive,fun i => (h.edges i).trans e,h.arity⟩

theorem join_shape (h : ∀ i, (f i).Shape n m) (g : ∀ i, 0 < w i) : (join w f).Shape n m :=
  ⟨fun i => Nat.mul_pos ((h i.1).positive i.2) (g _),
    fun i => (h i.1).edges i.2, fun i => (h i.1).arity i.2⟩

inductive End (k : Subfield ℂ) (Γ : Menu) (D : Diagram X)
    (s : ∀ e, Layout.Sectors (D.W e).ι) : Expansion k Γ X → Prop
  | dead (r : ∀ e, ResidualData k Γ (D.W e).wire (s e)) (p : D.labels k Γ s)
      (y : Data (D.EdgesOf s) p.node) (t : Minimum k ⊤ Γ _ p.node (p.expose D.state) y)
      (zero : ∃ i, IsEmpty (Active y i)) : End k Γ D s empty
  | regular (l : WalkSum k Γ D) (chosen : l.sectors = s) : End k Γ D s (single l)

theorem finish [IsAlgClosed k] [ConjField k] (t : Terminal k Γ ps ls)
    (h : Input k Γ ps ls D) : ∃ z, End k Γ D (t.cuts h) z := by
  let s := t.cuts h
  have a e := (t.selected h e).1
  obtain ⟨p⟩ := choose_labels (R := D.EdgesOf s) D.G (fun e => (a e).shown)
  obtain ⟨y,m,w⟩ :=
    (p.family h.available D.closed a).ordinary t.over t.free (t.ordinary h p) D.closed
  rcases w with ⟨i,_⟩|⟨g,b⟩
  · exact ⟨_,.dead a p y m i⟩
  obtain ⟨n,l,_⟩ := b
  exact ⟨_,.regular ⟨s,a,p,y,m,g,n,l⟩ rfl⟩

variable {s : ∀ e, Layout.Sectors (D.W e).ι}

theorem End.value_eq {u : Expansion k Γ X} (h : End k Γ D s u) :
    u.value = D.scalar := by
  cases h with
  | dead _ p _ t z =>
    rw [value_empty,scalar,← p.total]
    symm
    refine Finset.sum_eq_zero fun b _ => t.zero D.closed b ?_
    obtain ⟨i,g⟩ := z
    exact fun r => g.false ⟨b i,r.2 i⟩
  | regular l _ => exact (value_single l).trans l.correct

theorem End.shape {u : Expansion k Γ X} (h : End k Γ D s u)
    (a : ∀ i, D.arity i ≤ m) : u.Shape (Fintype.card D.E) m := by
  cases h with
  | dead => exact ⟨fun i => Empty.elim i,fun i => Empty.elim i,fun i => Empty.elim i⟩
  | regular => exact ⟨fun _ => Nat.one_pos,fun _ => le_rfl,fun _ => a⟩

end Diagram.Expansion
end Holant.Tower
