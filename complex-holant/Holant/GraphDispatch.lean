import Holant.GraphForkStep

/-!
# Graph operations in the fixed menu

A full graph can be evaluated by walks, reduced by a simultaneous
split, or has an occupied measured port of dimension at least two
with both families of outputs already installed.
-/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica Layout Layout.Compression Layout.Network

variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q r : Port}
    {ps qs rs xs ys : List Port} {ls ms : List LineType}
    {X : Type} [Fintype X]
open Measurement
variable {d : ℕ} {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {v : J → J ⊕ J → ℤ}

structure Operations (k : Subfield ℂ) (Γ : Menu) (v : J → J ⊕ J → ℤ)
    (ps : List Port) : Prop where
  over : Γ.over k
  noQ : NoQ k Γ
  closed : ClosedPorts k Γ ps
  actions : ∀ p ∈ ps, Action k Γ v ps p

theorem Equipped.operations (h : Equipped k Γ d ps) :
    ∃ (N : ℕ) (_ : Nonempty (Index (2 * N)))
      (v : Index (2 * N) → Index (2 * N) ⊕ Index (2 * N) → ℤ),
      0 < N ∧ Fintype.card (Index (2 * N) ⊕ Index (2 * N)) = 16 * N ∧
      IntegerRows (2 * N) v ∧ Operations k Γ v ps := by
  obtain ⟨N,f,v,z,l,c,w⟩ := h.actions
  exact ⟨N,f,v,z,l,c,h.over,h.noQ,h.closed,w⟩

namespace Diagram
variable {D : Diagram X} [IsAlgClosed k] [ConjField k]

def Occupied (k : Subfield ℂ) (Γ : Menu) (v : J → J ⊕ J → ℤ)
    (ps : List Port) (D : Diagram X) :=
  ∃ (p : Port) (a : Device k Γ p.wire v), (∃ i, D.W i = p) ∧ 1 < p.size ∧ a.Installed ps

theorem Input.dispatch (h : Input k Γ ps [] D) (o : Operations k Γ v ps) :
    WalkEvaluation k Γ D.closed D.state ∨
    (∃ T : Diagram X, ForkStep k Γ ps D T ∧ Input k Γ ps [] T ∧ Growth 2 D T ∧
      T.scalar = D.scalar ∧ T.potential < D.potential) ∨ Occupied k Γ v ps D := by
  by_cases r : ∀ e, ResidualWire k Γ (D.W e).wire
  · exact Or.inl (h.finish o.over o.noQ r)
  push Not at r
  obtain ⟨i,r⟩ := r
  cases o.actions _ (h.all i).1 with
  | residual t => exact (r t).elim
  | measured c a t => exact Or.inr (Or.inr ⟨D.W i,a,⟨i,rfl⟩,c,t⟩)
  | split m n s t f =>
    exact Or.inr (Or.inl (h.fork f.fork.some o.over o.closed.ready i rfl m n s t))

omit [IsAlgClosed k] [ConjField k] in
/-- The measured operation may return to a deficient graph. Compress
all its edges again before using the next instruction. -/
theorem SupportedOn.restart (h : SupportedOn k Γ ps D) (o : Operations k Γ v ps) :
    (ZeroMinimum D.state ∧ D.scalar = 0) ∨
    ∃ T : Diagram X, CompressionStep k Γ ps D T ∧ Input k Γ ps [] T ∧
      T.scalar = D.scalar ∧ T.potential ≤ D.potential ∧
      Fintype.card T.E = Fintype.card D.E ∧ T.arity = D.arity := by
  rcases h.compress o.closed (.enlarge (.start o.over)) with z|⟨T,g,u,l,a⟩
  · exact Or.inl z
  exact Or.inr ⟨T,g,u,l,g.bound,a⟩

end Diagram
end Holant.Tower
