import Holant.PortBudget

/-! # Simultaneous alternatives on a fixed list of reusable ports -/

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

variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {v : J → J ⊕ J → ℤ}

inductive Instruction (k : Subfield ℂ) (Γ : Menu) (v : J → J ⊕ J → ℤ) (ps : List Port)
    (p : Port) : Prop
  | residual (test : ResidualWire k Γ p.wire)
  | measured (device : Measured k Γ p.wire v)
  | split {q r : Port} (left : q ∈ ps) (right : r ∈ ps)
      (smaller : q.size < p.size) (other : r.size < p.size)
      (factor : Factorization k Γ p.wire q.wire r.wire)

theorem Instruction.keep (h : Instruction k Γ v ps p) (e : Extends k Γ Δ) (s : ps ⊆ qs) :
    Instruction k Δ v qs p := by
  cases h with
  | residual t => exact .residual (t.keep e)
  | measured t => exact .measured (t.keep e)
  | split a b u t f => exact .split (s a) (s b) u t (f.keep e)

def Instructions (k : Subfield ℂ) (Γ : Menu) (ps : List Port) : Prop :=
  ∃ (N : ℕ) (_ : Nonempty (Index (2 * N)))
    (v : Index (2 * N) → Index (2 * N) ⊕ Index (2 * N) → ℤ),
    0 < N ∧ Fintype.card (Index (2 * N) ⊕ Index (2 * N)) = 16 * N ∧
    IntegerRows (2 * N) v ∧ ∀ p ∈ ps, Instruction k Γ v ps p

theorem Instructions.restore (h : Instructions k Γ ps)
    (e : Extends k Γ Δ) (m : q ∈ ps) (n : r ∈ ps) (u : q.size < p.size) (t : r.size < p.size)
    (g : Factorization k Δ p.wire q.wire r.wire) : Instructions k Δ (p :: ps) := by
  obtain ⟨N,f,v,z,l,c,w⟩ := h
  refine ⟨N,f,v,z,l,c,?_⟩
  intro b hb
  rcases List.mem_cons.mp hb with rfl|a
  · exact .split (List.mem_cons_of_mem _ m) (List.mem_cons_of_mem _ n) u t g
  exact (w _ a).keep e (List.subset_cons_of_subset _ (List.Subset.refl _))

/-- Each extra type comes with an entire closed sublist. This condition
can be used during induction while a parent type is temporarily absent. -/
structure Completion (k : Subfield ℂ) (Γ : Menu) (d : ℕ) (ps qs : List Port) : Prop where
  subset : ps ⊆ qs
  sizes : ∀ q ∈ qs, q.size ≤ d
  extra : ∀ q ∈ qs, q ∈ ps ∨ ∃ bs : List Port, q ∈ bs ∧ bs ⊆ qs ∧ ClosedPorts k Γ bs
  actions : Instructions k Γ qs

theorem Completion.closed (h : Completion k Γ d ps qs) (t : ClosedPorts k Γ ps) :
    ClosedPorts k Γ qs := by
  have g : ∀ q ∈ qs, ∃ bs : List Port, q ∈ bs ∧ bs ⊆ qs ∧ ClosedPorts k Γ bs := by
    intro q m
    exact (h.extra q m).elim (fun u => ⟨ps,u,h.subset,t⟩) id
  constructor
  · intro q m
    obtain ⟨_,u,_,s⟩ := g q m
    exact s.ready q u
  intro Δ e q m P a b c
  obtain ⟨_,u,z,s⟩ := g q m
  obtain ⟨r,l,v⟩ := s.covers e q u P a b c
  exact ⟨r,z l,v⟩

theorem Completion.finished (h : Finished k Γ (fun i => (ps.get i).wire))
    (l : ∀ q ∈ ps, q.size ≤ d) : Completion k Γ d ps ps := by
  obtain ⟨N,f,v,z,t,c,u⟩ := h
  refine ⟨List.Subset.refl _,l,fun _ a => Or.inl a,N,f,v,z,t,c,?_⟩
  intro p hp
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
  exact (u i).elim Instruction.measured Instruction.residual

end Holant.Tower
