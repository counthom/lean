import Holant.GraphPolicy

/-!
# One equipment list for any finite collection of live wire types

The initial charts are chosen successively. Every earlier family of
charts still works after all later changes of coordinates.
-/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement Layout

variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q : Port}
    {ps rs qs : List Port} {d : ℕ}

variable [IsAlgClosed k] [ConjField k]

omit [ConjField k] in
theorem make_pools (hg : Γ.over k) (s : ∀ p ∈ ps, p.size ≤ d) (hp : Ready k Γ ps) :
    ∃ Δ qs, Passage k Γ Δ ∧ ps ⊆ qs ∧ ClosedPorts k Δ qs ∧
      (∀ q ∈ qs, q.size ≤ d) ∧ qs.length ≤ ps.length * (1 + allowance d) := by
  induction ps generalizing Γ with
  | nil =>
    exact ⟨Γ,[],.enlarge (.start hg),List.Subset.refl _,
      ⟨by simp [Ready],by simp⟩,by simp,by simp⟩
  | cons p ps ih =>
    have u := s p List.mem_cons_self
    obtain ⟨Ω,xs,e,g⟩ := make_pool hg u (hp p List.mem_cons_self)
    obtain ⟨Δ,ys,t,a,r,l,b⟩ := ih e.reach.over
      (fun q m => s _ (List.mem_cons_of_mem _ m))
      (fun q m => e.identity (hp _ (List.mem_cons_of_mem _ m)))
    refine ⟨Δ,xs ++ ys,e.trans t,?_,(g.move t).closed.append r,?_,?_⟩
    · intro q h
      rcases List.mem_cons.mp h with rfl|z
      · exact List.mem_append_left _ g.root
      exact List.mem_append_right _ (a z)
    · intro q h
      exact (List.mem_append.mp h).elim (fun z => (g.sizes q z).trans u) (l q)
    rw [List.length_append,List.length_cons,add_mul,one_mul,add_comm]
    exact Nat.add_le_add b g.count

def listBound (d : ℕ) (ps : List Port) := ps.length * (1 + allowance d) * radix d ^ d

theorem list_library (hg : Γ.over k) (hq : NoQ k Γ) (s : ∀ p ∈ ps, p.size ≤ d)
    (hp : Ready k Γ ps) :
    ∃ Δ qs, Passage k Γ Δ ∧ ps ⊆ qs ∧ Library k Δ d qs ∧ qs.length ≤ listBound d ps := by
  obtain ⟨Ω,xs,e,a,r,u,b⟩ := make_pools hg s hp
  obtain ⟨Δ,qs,t,g,l⟩ := complete_ports xs d e.reach.over (hq.later e.reach) r.ready u
  exact ⟨Δ,qs,e.trans t,(fun _ h => g.subset (a h)),
    ⟨t.reach.over,hq.later (e.trans t).reach,g.closed (r.later t),g.sizes,g.actions⟩,
    l.trans ((budget_limit u).trans (Nat.mul_le_mul_right _ b))⟩

theorem list_equipment (hg : Γ.over k) (hq : NoQ k Γ) (u : 0 < d) (s : ∀ p ∈ ps, p.size ≤ d)
    (hp : Ready k Γ ps) :
    ∃ Δ qs ls, Passage k Γ Δ ∧ ps ⊆ qs ∧ Library k Δ d qs ∧ qs.length ≤ listBound d ps ∧
      ThinList k Δ ls ∧ Equipped k Δ d (qs ++ ls) := by
  obtain ⟨Ω,qs,e,a,g,l⟩ := list_library hg hq s hp
  obtain ⟨Δ,ls,t,r,c⟩ := g.install u
  exact ⟨Δ,qs,ls,e.trans (.enlarge t),a,g.keep t,l,r,c⟩

end Holant.Tower
