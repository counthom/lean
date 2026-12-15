import Holant.PortCompletion
import Holant.UniformEntry

/-!
# A finite list closed under both splitting and compression

There is one menu, one code and a list of ports for the entire
signature set. Both children of each chosen split belong to the list.
The compression assertion applies again to every diagram on that list,
even if it uses an earlier type or has lost full cuts.
-/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica
variable {Γ Δ Ω : Menu} {k : Subfield ℂ}
    {A B I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {a : Bundle A} {b : Bundle B} {p q : Port}
variable {ps qs : List Port} {r : Port}
open Measurement
variable {d : ℕ} {xs ys zs : List Port} {b c : Port}

structure Library (k : Subfield ℂ) (Γ : Menu) (d : ℕ) (ps : List Port) : Prop where
  over : Γ.over k
  noQ : NoQ k Γ
  closed : ClosedPorts k Γ ps
  sizes : ∀ p ∈ ps, p.size ≤ d
  actions : Instructions k Γ ps

theorem Library.keep (h : Library k Γ d ps) (e : Extends k Γ Δ) : Library k Δ d ps := by
  obtain ⟨N,f,v,z,l,c,w⟩ := h.actions
  exact ⟨e.over,h.noQ.later e.reach,h.closed.later (.enlarge e),h.sizes,
    N,f,v,z,l,c,fun p a => (w p a).keep e (List.Subset.refl _)⟩

def libraryBound (p : Port) := chartBound p * radix p.size ^ p.size

theorem library [IsAlgClosed k] [ConjField k] (hg : Γ.over k) (hq : NoQ k Γ) (p : Port) :
    ∃ Δ ps qs, Passage k Γ Δ ∧ FutureAtlas k Δ p ps ∧ ps ⊆ qs ∧
      Library k Δ p.size qs ∧ qs.length ≤ libraryBound p := by
  obtain ⟨Ω,ps,e,a,b,_⟩ := future_atlas hg p
  obtain ⟨Δ,qs,t,w,l⟩ := complete_ports ps p.size e.reach.over (hq.later e.reach) a.ready a.sizes
  have g := e.trans t
  exact ⟨Δ,ps,qs,g,a.later t,w.subset,
    ⟨t.reach.over,hq.later g.reach,w.closed (a.closed.later t),w.sizes,w.actions⟩,
    l.trans ((budget_limit a.sizes).trans (Nat.mul_le_mul_right _ b))⟩

end Holant.Tower

namespace Holant
open Classical Layout Layout.Compression Replica Tower

variable {I X E : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    [Fintype X] [Fintype E] {F : Finset (Signature I)} {k : Subfield ℂ}
    {Γ : Menu} {ps qs : List Tower.Port}

def Instance.Start (H : Instance F X E) (k : Subfield ℂ) (Γ : Menu) (qs : List Tower.Port) :=
  ∃ y : State (Instance.types (I := I)) H.ports, Compression.Limit H.state y ∧
    Compression.Available k Γ y ∧ closedValue y = H.value ∧ Initialized k Γ qs y

theorem Instance.start (H : Instance F X E) (e : Passage k (Signature.initial F) Γ)
    (a : FutureAtlas k Γ (domainPort I) ps) (s : ps ⊆ qs) : H.Start k Γ qs := by
  obtain ⟨y,d,h,v,_⟩ := H.available.passage e H.closed
  refine ⟨y,h,d,v.trans H.value_eq,?_⟩
  have l (i : E) : Live Γ (types (I := I) i).wire :=
    (live_draw (e.identity (H.live i).identity)).left
  have g : Passage k Γ Γ := .enlarge (.start e.reach.over)
  rcases compress_into H.closed d l (.start e.reach.over) (fun _ => s) (fun _ => a.future g)
      with z|⟨V,J,L,t,_⟩
  · exact Or.inl z
  exact Or.inr ⟨V,J,L,t⟩

def UniformLibrary (k : Subfield ℂ) (F : Finset (Signature I)) : Prop :=
  ∃ (Γ : Menu) (qs : List Tower.Port), Passage k (Signature.initial F) Γ ∧
    Library k Γ (Fintype.card I) qs ∧ qs.length ≤ libraryBound (domainPort I) ∧
    ∀ {X E : Type} [Fintype X] [Fintype E] (H : Instance F X E), H.Start k Γ qs

theorem uniform_library [IsAlgClosed k] [ConjField k] (F : Finset (Signature I))
    (hf : ∀ f ∈ F, ∀ i, f.value i ∈ k)
    (h : ¬ Obstruction k (Signature.initial F)) : UniformLibrary k F := by
  obtain ⟨Γ,ps,qs,e,a,s,t,l⟩ := library (Signature.initial_over hf)
    (no_obstruction.mp h) (domainPort I)
  exact ⟨Γ,qs,e,t,l,fun H => H.start e a s⟩

theorem complex_library (F : Finset (Signature I)) :
    let k := Signature.coefficients F
    (¬Obstruction k (Signature.initial F) ↔ PositiveBlocks k (Signature.initial F)) ∧
    (¬Obstruction k (Signature.initial F) ↔ ThreeGroups k (Signature.initial F)) ∧
    (¬Obstruction k (Signature.initial F) → UniformLibrary k F) :=
  ⟨(complex_inputs F).1,(complex_inputs F).2.1,uniform_library F (Signature.entries_mem F)⟩

end Holant
