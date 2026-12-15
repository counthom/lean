import Holant.UniformResources
import Holant.UniformExecute
import Holant.UniformShape
import Holant.UniformCorrect

/-! # A single compression before the uniform program -/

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
variable (p : UniformProgram k Δ ps [] d)

def Computes (D : Diagram X) (m : ℕ) (u : Diagram.Expansion k p.finish X) : Prop :=
  p.Small (Fintype.card D.E) m D ∧
  ∃ y : State D.W D.G, Compression.Limit D.state y ∧
    Compression.Available k Δ y ∧
    ((ZeroMinimum y ∧ u = Diagram.Expansion.empty) ∨
      ∃ (V : D.E → Port) (J : Rect D.W V) (L : Rect V D.W),
        Compressed k Δ ps y V J L ∧
        ∃ r : Runs k p ((D.move y).converted V J L) m u,
          r.Every (p.Small (Fintype.card D.E) m))

theorem start [IsAlgClosed k] [ConjField k] (e : Passage k Γ Δ)
    (D : Diagram X) (h : Compression.Available k Γ D.state)
    (l : ∀ i, Live Δ (D.W i).wire)
    {f : D.E → List Port} (sub : ∀ i, f i ⊆ ps)
    (a : ∀ i, Atlas k Δ Δ (D.W i) (f i)) (b : ∀ i, D.arity i ≤ m) :
    ∃ u, p.Computes D m u := by
  obtain ⟨y,d,t,_⟩ := h.passage e D.closed
  rcases compress_into D.closed d l (.start e.reach.over) sub a with z|⟨V,J,L,g,_⟩
  · exact ⟨_,p.small_input D b,y,t,d,Or.inl ⟨z,rfl⟩⟩
  obtain ⟨u,⟨v⟩⟩ := p.execute ((D.move y).converted V J L)
    (Diagram.Input.initial g.available g.types g.full) b
  exact ⟨u,p.small_input D b,y,t,d,Or.inr ⟨V,J,L,g,v,v.bounded⟩⟩

variable {p} {u : Diagram.Expansion k p.finish X}

theorem Computes.correct (h : p.Computes D m u) : u.traceSum = D.scalar := by
  obtain ⟨_,y,t,_,z⟩ := h
  rcases z with ⟨a,rfl⟩|⟨_,_,_,g,r,_⟩
  · exact Diagram.Expansion.empty.traceSum_eq.trans
      (Diagram.Expansion.value_empty.trans ((a.value D.closed).symm.trans (t.value D.closed)))
  exact r.formula.trans (g.value.trans (t.value D.closed))

theorem Computes.shape (h : p.Computes D m u) :
    u.Shape (2 ^ d * Fintype.card D.E) (p.degree m) := by
  obtain ⟨_,_,_,_,z⟩ := h
  rcases z with ⟨_,rfl⟩|⟨_,_,_,_,r,_⟩
  · exact ⟨fun i => Empty.elim i,fun i => Empty.elim i,fun i => Empty.elim i⟩
  exact r.shape

end UniformProgram
end Holant.Tower
