import Holant.ProgramTerminal

/-!
# Consecutive splits before a measurement or terminal

The prefix is selected from the program before seeing the graph.
Every stage has a common orbit limit. Each graph changes only by that
limit and by simultaneous application of the signed strand converters.
-/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica Layout Layout.Compression Layout.Network

variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q r : Port}
    {ps qs rs xs ys : List Port} {ls ms : List LineType}
    {X : Type} [Fintype X]
open Measurement
variable {d n m : ℕ}

inductive Prefix (k : Subfield ℂ) :
    Menu → List Port → List LineType → Menu → List Port → List LineType → ℕ → Type 1
  | last {Γ Δ : Menu} {ps : List Port} {ls ms : List LineType} (stage : Stage k Γ Δ ls ms) : Prefix k Γ ps ls Δ ps ms 0
  | step {Γ Δ Ω : Menu} {xs ys qs : List Port} {ls ms ns : List LineType} {d : ℕ} {p q r : Port}
      (stage : Stage k Γ Δ ls ms) (left : q.size < p.size) (right : r.size < p.size)
      (fork : Fork k Δ p q r)
      (next : Prefix k Δ (xs ++ q :: r :: ys) ms Ω qs ns d) :
      Prefix k Γ (xs ++ p :: ys) ls Ω qs ns (d+1)

/-- The next non-split node and the unconsumed subtree. -/
inductive Stop (k : Subfield ℂ) (Γ : Menu) (ps : List Port) (ls : List LineType) : ℕ → Type 1
  | leaf (t : Terminal k Γ ps ls) : Stop k Γ ps ls 0
  | measure {rs qs : List Port} {d b N : ℕ} [Nonempty (Index (2 * N))]
      {v : Index (2 * N) → Index (2 * N) ⊕ Index (2 * N) → ℤ}
      (positive : 0 < N)
      (length : Fintype.card (Index (2 * N) ⊕ Index (2 * N)) = 16 * N)
      (code : IntegerRows (2 * N) v) (batch : Schedule k Γ v ps rs qs (b+1))
      (bound : weight qs + (b+1) ≤ weight ps)
      (support : Terminal k Γ rs (ls ++ batch.leftLines)) (shared : SharedSectors support qs)
      (next : Program k Γ qs (ls ++ batch.rightLines) d) : Stop k Γ ps ls (d+1)

theorem Program.prefix (w : Program k Γ ps ls d) :
    ∃ Δ qs ms n m, n + m = d ∧ Nonempty (Prefix k Γ ps ls Δ qs ms n) ∧ Nonempty (Stop k Δ qs ms m) := by
  induction w with
  | leaf a b => exact ⟨_,_,_,0,0,rfl,⟨.last a⟩,⟨.leaf b⟩⟩
  | split s a b f _ ih =>
    obtain ⟨Δ,z,l,n,m,e,⟨u⟩,v⟩ := ih
    exact ⟨Δ,z,l,n+1,m,by omega,⟨.step s a b f u⟩,v⟩
  | measure s a b c f g t h w _ =>
    exact ⟨_,_,_,0,_,Nat.zero_add _,⟨.last s⟩,⟨.measure a b c f g t h w⟩⟩

namespace Prefix

theorem data (u : Prefix k Γ ps ls Δ qs ms n) :
    Passage k Γ Δ ∧ AvailableLines k Δ ms ∧ NoQ k Δ ∧ weight qs + n ≤ weight ps := by
  induction u with
  | last s => exact ⟨s.step,s.lines,s.free,le_rfl⟩
  | @step _ _ _ xs ys _ _ _ _ _ _ _ _ s a b _ _ ih =>
    have t := weight_decrease xs ys a b
    exact ⟨s.step.trans ih.1,ih.2.1,ih.2.2.1,by omega⟩

def Runs : {Γ Δ : Menu} → {ps qs : List Port} → {ls ms : List LineType} → {n : ℕ} →
    Prefix k Γ ps ls Δ qs ms n → Diagram X → Diagram X → Prop
  | _,_,_,_,_,_,_, .last _, D,T =>
    ∃ y : State D.W D.G, Compression.Limit D.state y ∧ T = D.move y
  | _,_,_,_,_,_,_, @Prefix.step _ _ Ω _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ next, D,T =>
    ∃ (y : State D.W D.G) (d : ∀ e, Strand.System (D.W e)),
      Compression.Limit D.state y ∧ (∀ e, (d e).Legal k Ω) ∧
      Diagram.Growth 2 D ((D.move y).divide d) ∧ Runs next ((D.move y).divide d) T

theorem execute (u : Prefix k Γ ps ls Δ qs ms n) (D : Diagram X) (h : Diagram.Input k Γ ps ls D) :
    ∃ T : Diagram X, u.Runs D T ∧ Diagram.Input k Δ qs ms T ∧
      Diagram.Growth (2^n) D T ∧ T.scalar = D.scalar := by
  induction u generalizing D with
  | last s =>
    obtain ⟨y,e,g,r⟩ := h.stage s
    exact ⟨D.move y,⟨y,e,rfl⟩,g,by simp [Diagram.Growth,Diagram.move,Diagram.arity],r⟩
  | @step _ _ _ _ _ _ _ _ _ n _ _ _ s a b f _ ih =>
    obtain ⟨y,d,l,m,g,v,r⟩ := h.split s f
    obtain ⟨T,e,hT,c,t⟩ := ih _ v
    exact ⟨T,⟨y,d,l,m,g,e⟩,hT,by rw [pow_succ]; exact g.trans c,t.trans r⟩

end Prefix
end Holant.Tower
