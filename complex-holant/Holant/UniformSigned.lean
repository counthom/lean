import Holant.UniformHolant
import Holant.SignedArity

/-! # A common program for all signed instances on the same list of complex tables -/

open Matrix
noncomputable section
namespace Holant
open Classical Layout Layout.Compression Replica Tower

variable {X E : Type} [Fintype X] [Fintype E] {k : Subfield ℂ}
    {Γ Δ Ω : Menu} {ps qs rs : List Tower.Port} {d n : ℕ}
namespace SignedInstance
variable (H : SignedInstance Γ X E)

def Uniform (p : UniformProgram k Δ ps [] d) : Prop :=
  ∃ u : Diagram.Expansion k p.finish X,
    p.Computes H.diagram (Menu.arityBound Γ) u ∧ u.traceSum = H.value ∧
    u.Estimates p.peak d (Fintype.card E) ∧
    u.Shape (2 ^ d * Fintype.card E) (p.degree (Menu.arityBound Γ))

theorem uniform [IsAlgClosed k] [ConjField k] (e : Passage k Γ Δ)
    (s : Menu.ports Γ ⊆ ps) (a : ClosedPorts k Δ ps) (p : UniformProgram k Δ ps [] d) :
    H.Uniform p := by
  have l (i : E) : Live Δ (H.types i).wire :=
    (live_draw (e.identity (H.live i).identity)).left
  have g : Passage k Δ Δ := .enlarge (.start e.reach.over)
  have f (i : E) : H.types i ∈ ps := s ((H.supported (k := k)).2 i)
  obtain ⟨u,h⟩ := p.start e H.diagram H.available l (f := fun i => permitted ps (H.types i))
    (fun i => permitted_subset (f i)) (fun i => a.atlas g (f i)) H.degree_bound
  exact ⟨u,h,h.correct.trans H.scalar,h.estimates,h.shape⟩

end SignedInstance

def SignedUniformExecution (k : Subfield ℂ) (Γ : Menu) : Prop :=
  ∃ (Δ : Menu) (ps : List Tower.Port) (d : ℕ) (p : UniformProgram k Δ ps [] d),
    Passage k Γ Δ ∧ Menu.ports Γ ⊆ ps ∧ Library k Δ (Menu.maxSize Γ) ps ∧
    ps.length ≤ listBound (Menu.maxSize Γ) (Menu.ports Γ) ∧ d ≤ Tower.weight ps ∧
    Tower.weight ps ≤ listBound (Menu.maxSize Γ) (Menu.ports Γ) * Tower.Diagram.units (Menu.maxSize Γ) ∧
    Passage k Δ p.finish ∧ NoQ k p.finish ∧
    ∀ {X E : Type} [Fintype X] [Fintype E] (H : SignedInstance Γ X E), H.Uniform p

theorem signed_uniform_execution [IsAlgClosed k] [ConjField k]
    (hg : Γ.over k) (h : NoQ k Γ) : SignedUniformExecution k Γ := by
  obtain ⟨Δ,ps,e,s,b,c⟩ := list_library hg h Menu.size (Menu.ready Γ)
  obtain ⟨d,⟨p⟩⟩ := UniformProgram.compile ps [] e.reach.over (h.later e.reach)
    b.closed.ready (by simp [AvailableLines])
  exact ⟨Δ,ps,d,p,e,s,b,c,p.depth,
    (weight_bound ps _ b.sizes).trans (Nat.mul_le_mul_right _ c),
    p.passage.1,p.passage.2,fun H => H.uniform e s b.closed p⟩

theorem signed_uniform_holant (Γ : Menu) :
    let k := Menu.coefficients Γ
    (¬Obstruction k Γ ↔ PositiveBlocks k Γ) ∧
    (¬Obstruction k Γ ↔ ThreeGroups k Γ) ∧
    (¬Obstruction k Γ → SignedUniformExecution k Γ) :=
  ⟨no_obstruction.trans noQ_iff_blocks,no_obstruction.trans noQ_iff_threeGroups,
    fun z => signed_uniform_execution (Menu.entries_mem Γ) (no_obstruction.mp z)⟩

end Holant
