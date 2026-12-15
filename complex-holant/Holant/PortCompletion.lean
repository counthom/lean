import Holant.PortInstructions

/-!
# Restoring every split at one final menu

The finite family of simultaneous alternatives includes the parent
as well as both children. Any rank reduction can therefore reuse
earlier types. The length bound counts all repeated list entries.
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

theorem Completion.restore {ws : List Port} (h : Completion k Γ d (xs ++ qs ++ zs ++ ys) ws)
    (m : Pool k Γ d q qs) (n : Pool k Γ d b zs)
    (e : Extends k Γ Δ) (s : p.size ≤ d) (u : q.size < p.size) (t : b.size < p.size)
    (g : Factorization k Δ p.wire q.wire b.wire) :
    Completion k Δ d (xs ++ p :: ys) (p :: ws) := by
  have v : xs ++ qs ++ zs ++ ys ⊆ p :: ws :=
    List.subset_cons_of_subset _ h.subset
  refine ⟨?_,?_,?_,h.actions.restore e (h.subset (by simp [m.root]))
    (h.subset (by simp [n.root])) u t g⟩
  · intro a ha
    simp only [List.mem_append,List.mem_cons] at ha
    rcases ha with z|rfl|z
    · exact v (by simp [z])
    · exact List.mem_cons_self
    exact v (by simp [z])
  · intro a ha
    rcases List.mem_cons.mp ha with rfl|z
    · exact s
    exact h.sizes _ z
  intro a ha
  rcases List.mem_cons.mp ha with rfl|z
  · exact Or.inl (by simp)
  rcases h.extra _ z with i|⟨bs,j,f,w⟩
  · simp only [List.mem_append] at i
    rcases i with ((j|j)|j)|j
    · exact Or.inl (by simp [j])
    · exact Or.inr ⟨qs,j,fun _ l => v (by simp [l]),m.closed.later (.enlarge e)⟩
    · exact Or.inr ⟨zs,j,fun _ l => v (by simp [l]),n.closed.later (.enlarge e)⟩
    exact Or.inl (by simp [j])
  exact Or.inr ⟨bs,j,List.subset_cons_of_subset _ f,w.later (.enlarge e)⟩

theorem length_le_budget (d : ℕ) (ps : List Port) : ps.length ≤ budget d ps := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.length_cons,add_comm]
    exact Nat.add_le_add (pow_pos (show 0 < radix d by unfold radix; omega) p.size) ih

theorem complete_ports [IsAlgClosed k] [ConjField k] {Γ : Menu} (ps : List Port) (d : ℕ)
    (hg : Γ.over k) (hq : NoQ k Γ) (a : Ready k Γ ps) (size : ∀ p ∈ ps, p.size ≤ d) :
    ∃ Δ qs, Passage k Γ Δ ∧ Completion k Δ d ps qs ∧ qs.length ≤ budget d ps := by
  obtain ⟨Λ,e,h⟩ := split_or_finish (T := Fin ps.length)
    (W := fun j => (ps.get j).ι) (w := fun j => (ps.get j).wire) hg hq
    (fun j => a _ (List.get_mem _ j))
  rcases h with ⟨j,s⟩|done
  · let p := ps.get j
    have hp : p ∈ ps := List.get_mem _ _
    obtain ⟨xs,ys,he⟩ := List.mem_iff_append.mp hp
    obtain ⟨Ω,q,b,u,hq',hb,g⟩ := s.factors
    have y : Passage k Γ Ω := e.trans (.enlarge u)
    obtain ⟨iq,ib⟩ := g.identities u.over
    have sq := hq'.le.trans (size p hp)
    have sb := hb.le.trans (size p hp)
    obtain ⟨Ξ,qs,t,m⟩ := make_pool u.over sq iq
    obtain ⟨Θ,zs,f,n⟩ := make_pool t.reach.over sb (t.identity ib)
    have r := m.move f
    have w := (y.trans t).trans f
    have i : ∀ q ∈ xs ++ qs ++ zs ++ ys, Has k Θ q.wire 1 ∧ q.size ≤ d := by
      intro q hq
      simp only [List.mem_append] at hq
      rcases hq with ((l|l)|l)|l
      · have j : q ∈ ps := by rw [he]; simp [l]
        exact ⟨w.identity (a _ j), size _ j⟩
      · exact ⟨r.closed.ready _ l,(r.sizes _ l).trans sq⟩
      · exact ⟨n.closed.ready _ l,(n.sizes _ l).trans sb⟩
      have j : q ∈ ps := by rw [he]; simp [l]
      exact ⟨w.identity (a _ j), size _ j⟩
    have lt : budget d (xs ++ qs ++ zs ++ ys) < budget d ps :=
      (split_budget r n (p := p) hq' hb xs ys).trans_eq (congrArg (budget d) he.symm)
    obtain ⟨Ψ,ws,z,c,l⟩ := complete_ports _ d w.reach.over (hq.later w.reach)
      (fun q h => (i q h).1) (fun q h => (i q h).2)
    obtain ⟨Λ',v,g'⟩ := g.later u.over ((t.trans f).trans z)
    refine ⟨Λ',p :: ws,w.trans (z.trans (.enlarge v)),?_,Nat.succ_le_of_lt (l.trans_lt lt)⟩
    rw [he]
    exact c.restore (r.move z) (n.move z) v (size p hp) hq' hb g'
  exact ⟨Λ,ps,e,.finished done size,length_le_budget d ps⟩
termination_by budget d ps
decreasing_by exact lt

end Holant.Tower
