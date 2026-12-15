import Holant.ProgramEntry

/-!
# From a finite signature set to a uniform sequence of graph operations

Only the non-split node and its remaining subtree are left to process.
If that node is a terminal, or its measured types are unused, the
conclusion includes the walk formula for the original scalar.
-/

open Matrix
noncomputable section
namespace Holant
open Classical Layout Layout.Compression Replica Tower

variable {I X E : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    [Fintype X] [Fintype E] {F : Finset (Signature I)} {k : Subfield ℂ}
    {Γ Δ : Menu} {ps qs : List Tower.Port} {ms : List LineType} {n m : ℕ}

namespace Instance
variable (H : Instance F X E)

abbrev diagram (y : State (types (I := I)) H.ports) : Diagram X :=
  ⟨E,types,H.ports,H.closed,y⟩

def Entry (u : Tower.Prefix k Γ ps [] Δ qs ms n) (w : Stop k Δ qs ms m) : Prop :=
  ∃ (y : State (types (I := I)) H.ports), Compression.Limit H.state y ∧
    Compression.Available k Γ y ∧ closedValue y = H.value ∧
    ((ZeroMinimum y ∧ H.value = 0) ∨
      ∃ (V : E → Tower.Port) (J : Rect (types (I := I)) V) (L : Rect V types)
        (T : Diagram X), Compressed k Γ ps y V J L ∧
        u.Runs ((H.diagram y).converted V J L) T ∧ Diagram.Input k Δ qs ms T ∧
        Diagram.Growth (2^n) (H.diagram y) T ∧ T.scalar = H.value ∧
        (¬ w.needed T → Diagram.Evaluated k Δ T))

theorem enter [IsAlgClosed k] [ConjField k] (e : Passage k (Signature.initial F) Γ)
    (a : FutureAtlas k Γ (domainPort I) ps)
    (u : Tower.Prefix k Γ ps [] Δ qs ms n) (w : Stop k Δ qs ms m) : H.Entry u w := by
  obtain ⟨y,d,h,v,_⟩ := H.available.passage e H.closed
  have b : closedValue y = H.value := v.trans H.value_eq
  refine ⟨y,h,d,b,?_⟩
  have l (i : E) : Live Γ (types (I := I) i).wire :=
    (live_draw (e.identity (H.live i).identity)).left
  have g : Passage k Γ Γ := .enlarge (.start e.reach.over)
  rcases compress_graph H.closed d l (.start e.reach.over) (fun _ => a.future g)
      with z|⟨V,J,L,t⟩
  · exact Or.inl ⟨z,b.symm.trans (z.value H.closed)⟩
  let D := (H.diagram y).converted V J L
  obtain ⟨T,f,c,r,p,j⟩ := u.enter w D (Diagram.Input.initial t.available t.types t.full)
  exact Or.inr ⟨V,J,L,T,t,f,c,r,p.trans (t.value.trans b),j⟩

end Instance

def UniformEntry (k : Subfield ℂ) (F : Finset (Signature I)) : Prop :=
  ∃ (Γ : Menu) (ps : List Tower.Port) (Δ : Menu) (qs : List Tower.Port) (ms : List LineType)
    (n m : ℕ) (u : Tower.Prefix k Γ ps [] Δ qs ms n) (w : Stop k Δ qs ms m),
    Passage k (Signature.initial F) Γ ∧
    FutureAtlas k Γ (domainPort I) ps ∧ ClosedPorts k Γ ps ∧
    ps.length ≤ chartBound (domainPort I) ∧ n + m ≤ Tower.weight ps ∧
    Tower.weight ps ≤ depthBound (Fintype.card I) ∧
    ∀ {X E : Type} [Fintype X] [Fintype E] (H : Instance F X E), H.Entry u w

theorem uniform_entry [IsAlgClosed k] [ConjField k] (F : Finset (Signature I))
    (hf : ∀ f ∈ F, ∀ i, f.value i ∈ k)
    (h : ¬ Obstruction k (Signature.initial F)) : UniformEntry k F := by
  obtain ⟨Γ,ps,e,a,b,c⟩ := future_atlas (Signature.initial_over hf) (domainPort I)
  obtain ⟨d,⟨p⟩⟩ := compile ps [] e.reach.over ((no_obstruction.mp h).later e.reach)
    a.ready (by simp [AvailableLines])
  obtain ⟨Δ,qs,ms,n,m,r,⟨u⟩,⟨w⟩⟩ := p.prefix
  exact ⟨Γ,ps,Δ,qs,ms,n,m,u,w,e,a,a.closed,b,r.trans_le p.depth,
    c,fun H => H.enter e a u w⟩

theorem complex_entry (F : Finset (Signature I)) :
    let k := Signature.coefficients F
    (¬Obstruction k (Signature.initial F) ↔ PositiveBlocks k (Signature.initial F)) ∧
    (¬Obstruction k (Signature.initial F) ↔ ThreeGroups k (Signature.initial F)) ∧
    (¬Obstruction k (Signature.initial F) → UniformEntry k F) :=
  ⟨(complex_inputs F).1,(complex_inputs F).2.1,uniform_entry F (Signature.entries_mem F)⟩

end Holant
