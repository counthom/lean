import Holant.PhaseLayer

/-!
# A uniform finite tree of compatible extensions

A split has a single continuation. A measured phase has a residual
leaf for the common-copy support test and a continuation for the
single-copy value. The latter uses every possible residual sector
but none of the measured types. The index counts the longest sequence
of strict reductions.
-/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement Layout Reversed

variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q : Port}

def ResidualList (k : Subfield ℂ) (Γ : Menu) (ps : List Port) : Prop :=
  ∀ p ∈ ps, ∃ s : Layout.Sectors p.ι, ResidualData k Γ p.wire s

inductive Plan (k : Subfield ℂ) : Menu → List Port → ℕ → Prop
  | leaf {Γ Δ ps} (step : Passage k Γ Δ) (rest : ResidualList k Δ ps) : Plan k Γ ps 0
  | split {Γ Δ xs ys d} {p q r : Port} (step : Passage k Γ Δ)
      (left : q.size < p.size) (right : r.size < p.size)
      (change : Factorization k Δ p.wire q.wire r.wire)
      (next : Plan k Δ (xs ++ q :: r :: ys) d) : Plan k Γ (xs ++ p :: ys) (d+1)
  | measure {Γ Δ ps rs qs d b N} [Nonempty (Index (2 * N))]
      {v : Index (2 * N) → Index (2 * N) ⊕ Index (2 * N) → ℤ}
      (step : Passage k Γ Δ) (positive : 0 < N)
      (length : Fintype.card (Index (2 * N) ⊕ Index (2 * N)) = 16 * N)
      (code : IntegerRows (2 * N) v) (phase : Phase k Δ v ps rs qs (b+1))
      (support : ResidualList k Δ rs) (next : Plan k Δ qs d) : Plan k Γ ps (d+1)

theorem Plan.depth {ps d} (h : Plan k Γ ps d) : d ≤ weight ps := by
  induction h with
  | leaf => exact Nat.zero_le _
  | split e l r f _ ih => exact Nat.succ_le_of_lt (ih.trans_lt (weight_decrease _ _ l r))
  | measure e p c r s _ _ ih =>
    have := s.bound
    omega

variable [IsAlgClosed k] [ConjField k]

theorem plan_list {Γ : Menu} (ps : List Port) (hg : Γ.over k) (hq : NoQ k Γ) (id : Ready k Γ ps) :
    ∃ d, Plan k Γ ps d := by
  obtain ⟨Λ,e,h⟩ := split_or_finish (T := Fin ps.length)
    (W := fun j => (ps.get j).ι) (w := fun j => (ps.get j).wire) hg hq
    (fun j => id _ (List.get_mem _ j))
  rcases h with ⟨j,s⟩|⟨N,f,v,m,d,r,l⟩
  · let z := ps.get j
    have hz : z ∈ ps := List.get_mem _ _
    obtain ⟨xs,ys,he⟩ := List.mem_iff_append.mp hz
    obtain ⟨Ω,b,c,u,hb,hc,g⟩ := s.factors
    have y : Passage k Γ Ω := e.trans (.enlarge u)
    have i : Ready k Ω (xs ++ b :: c :: ys) := by
      intro q hq
      obtain ⟨ib,ic⟩ := g.identities u.over
      rcases List.mem_append.mp hq with h|h
      · exact y.identity (id _ (by rw [he]; exact List.mem_append.mpr (Or.inl h)))
      rcases List.mem_cons.mp h with rfl|h
      · exact ib
      rcases List.mem_cons.mp h with rfl|h
      · exact ic
      exact y.identity (id _ (by rw [he]; simp [h]))
    have lt : weight (xs ++ b :: c :: ys) < weight ps :=
      (weight_decrease xs ys (p := z) hb hc).trans_eq (congrArg weight he.symm)
    obtain ⟨w,hw⟩ := plan_list _ u.over (hq.later y.reach) i
    exact ⟨w+1,he.symm ▸ Plan.split (p := z) y hb hc g hw⟩
  have ready : ∀ p ∈ ps, (1 < p.size ∧ Measured k Λ p.wire v) ∨ ResidualWire k Λ p.wire := by
    intro p hp
    by_cases c : 1 < p.size
    · obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
      exact (l i).imp_left (fun m => ⟨c,m⟩)
    have : Nonempty p.ι := p.wire.nonempty
    have d : 0 < p.size := Fintype.card_pos
    exact .inr (Thin.residual ⟨by omega,e.identity (id p hp)⟩)
  obtain ⟨Δ,rs,qs,b,u,z⟩ := Phase.prepare e.reach.over ready
  have y := e.trans (.enlarge u)
  cases b with
  | zero =>
    have rest : ResidualList k Δ rs := z.residual
    rw [z.zero rfl] at rest
    exact ⟨0,.leaf y rest⟩
  | succ b =>
    have lt : weight qs < weight ps := by have := z.bound; omega
    obtain ⟨w,hw⟩ := plan_list qs u.over (hq.later y.reach) z.ready
    exact ⟨w+1,.measure y m d r z z.residual hw⟩
termination_by weight ps
decreasing_by all_goals exact lt

end Holant.Tower

namespace Holant
open Tower

variable {I : Type} [Fintype I] [Nonempty I] [DecidableEq I] {k : Subfield ℂ}

theorem plan_signatures [IsAlgClosed k] [ConjField k] (F : Finset (Signature I))
    (hf : ∀ f ∈ F, ∀ i, f.value i ∈ k) (hq : NoQ k (Signature.initial F)) :
    (∀ f ∈ F, f.arity = 0) ∨ ∃ d ≤ Tower.Diagram.units (Fintype.card I),
      Plan k (Signature.initial F) [port (Bundle.atom I 0 true)] d := by
  by_cases h : ∀ f ∈ F, f.arity = 0
  · exact Or.inl h
  push Not at h
  obtain ⟨f,h,e⟩ := h
  have hr : Ready k (Signature.initial F) [port (Bundle.atom I 0 true)] := by
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact Draw.wire 0 true (input_used F h e)
  obtain ⟨d,t⟩ := plan_list _ (Signature.initial_over hf) hq hr
  exact Or.inr ⟨d,t.depth,t⟩

end Holant
