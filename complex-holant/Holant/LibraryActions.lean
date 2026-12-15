import Holant.DeviceOutputs

/-!
# One menu for every choice of outcomes on the whole finite list

The new ports are all one-dimensional. They can be used repeatedly
without increasing the list or changing the menu. A type of dimension
one is always assigned the residual action.
-/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement Layout Reversed

variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q : Port}
variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {v : J → J ⊕ J → ℤ}
    {ps rs qs : List Port} {b : ℕ}
variable {xs ys zs : List Port} {d : ℕ}

inductive Action (k : Subfield ℂ) (Γ : Menu) (v : J → J ⊕ J → ℤ) (ps : List Port)
    (p : Port) : Prop
  | residual (test : ResidualWire k Γ p.wire)
  | measured (large : 1 < p.size) (device : Device k Γ p.wire v) (lines : device.Installed ps)
  | split {q r : Port} (left : q ∈ ps) (right : r ∈ ps)
      (smaller : q.size < p.size) (other : r.size < p.size)
      (factor : Factorization k Γ p.wire q.wire r.wire)

theorem Action.keep (h : Action k Γ v ps p) (e : Extends k Γ Δ) (s : ps ⊆ qs) :
    Action k Δ v qs p := by
  cases h with
  | residual t => exact .residual (t.keep e)
  | measured a t i => exact .measured a (t.keep e) (i.keep e s)
  | split a b u t f => exact .split (s a) (s b) u t (f.keep e)

theorem Instruction.install (h : Instruction k Γ v ps p) (hg : Γ.over k)
    (a : Has k Γ p.wire 1) :
    ∃ Δ xs, Extends k Γ Δ ∧ ThinList k Δ xs ∧ Action k Δ v (ps ++ xs) p := by
  have g : Action k Γ v ps p → ∃ Δ xs, Extends k Γ Δ ∧ ThinList k Δ xs ∧
      Action k Δ v (ps ++ xs) p := fun w => ⟨Γ,[],.start hg,by simp [ThinList],by simpa using w⟩
  by_cases z : p.size = 1
  · exact g (.residual (Thin.residual ⟨z,a⟩))
  cases h with
  | residual t => exact g (.residual t)
  | split b c u t f => exact g (.split b c u t f)
  | measured m =>
    obtain ⟨t⟩ := m.device
    obtain ⟨Δ,xs,e,w,i⟩ := t.install hg
    have y : 0 < p.size := t.positive
    exact ⟨Δ,xs,e,w,.measured (by omega) (t.keep e) (i.keep (.start e.over) (by simp))⟩

theorem install_list (hg : Γ.over k) (s : Ready k Γ xs) (a : ∀ p ∈ xs, Instruction k Γ v ps p) :
    ∃ Δ ys, Extends k Γ Δ ∧ ThinList k Δ ys ∧ ∀ p ∈ xs, Action k Δ v (ps ++ ys) p := by
  induction xs with
  | nil => exact ⟨Γ,[],.start hg,by simp [ThinList],by simp⟩
  | cons p xs ih =>
    obtain ⟨Ω,ys,e,c,t⟩ := ih (fun q h => s q (by simp [h])) (fun q h => a q (by simp [h]))
    obtain ⟨Δ,zs,f,r,b⟩ := ((a p List.mem_cons_self).keep e (List.Subset.refl _)).install
      e.over (Draw.mono e.keep (s p List.mem_cons_self))
    refine ⟨Δ,ys ++ zs,e.trans f,?_,?_⟩
    · intro q h
      exact (List.mem_append.mp h).elim ((c.keep f) q) (r q)
    intro q h
    rcases List.mem_cons.mp h with rfl|u
    · exact b.keep (.start f.over) (by intro i hi; simp at hi ⊢; tauto)
    exact (t q u).keep f (by intro i hi; simp at hi ⊢; tauto)

/-- Every outcome of both measurements has a named port in this same
list, with both converters and the exact projected matrix. -/
structure Equipped (k : Subfield ℂ) (Γ : Menu) (d : ℕ) (ps : List Port) : Prop where
  over : Γ.over k
  noQ : NoQ k Γ
  closed : ClosedPorts k Γ ps
  sizes : ∀ p ∈ ps, p.size ≤ d
  actions : ∃ (N : ℕ) (_ : Nonempty (Index (2 * N)))
    (v : Index (2 * N) → Index (2 * N) ⊕ Index (2 * N) → ℤ),
    0 < N ∧ Fintype.card (Index (2 * N) ⊕ Index (2 * N)) = 16 * N ∧
    IntegerRows (2 * N) v ∧ ∀ p ∈ ps, Action k Γ v ps p

theorem Library.install (h : Library k Γ d ps) (u : 0 < d) :
    ∃ Δ xs, Extends k Γ Δ ∧ ThinList k Δ xs ∧ Equipped k Δ d (ps ++ xs) := by
  obtain ⟨N,c,w,t,z,j,g⟩ := h.actions
  obtain ⟨Δ,xs,e,l,a⟩ := install_list h.over h.closed.ready g
  refine ⟨Δ,xs,e,l,e.over,h.noQ.later e.reach,
    (h.closed.later (.enlarge e)).append l.closed,?_,N,c,w,t,z,j,?_⟩
  · intro p v
    exact (List.mem_append.mp v).elim (h.sizes p) (fun b => (l p b).1.le.trans u)
  intro p v
  exact (List.mem_append.mp v).elim (a p) fun b => .residual (l p b).residual

end Holant.Tower
