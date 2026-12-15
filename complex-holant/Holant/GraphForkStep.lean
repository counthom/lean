import Holant.GraphPotential

/-! # Reusing a split on every occurrence of its parent port -/

open Matrix
noncomputable section
namespace Holant.Tower
open Classical Replica Layout Layout.Compression Layout.Network

variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q r : Port}
    {ps qs rs xs ys : List Port} {ls ms : List LineType}
    {X : Type} [Fintype X]

namespace Diagram
variable {D : Diagram X}
open Strand Measurement
variable {d : ℕ} {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {v : J → J ⊕ J → ℤ}

def ForkStep (k : Subfield ℂ) (Γ : Menu) (ps : List Port) (D T : Diagram X) :=
  ∃ (p q r : Port) (_ : Fork k Γ p q r) (s : ∀ e, System (D.W e)),
    (∃ e, D.W e = p) ∧ q ∈ ps ∧ r ∈ ps ∧ q.size < p.size ∧ r.size < p.size ∧
    (∀ e, (s e).Legal k Γ) ∧
    (∀ e, D.W e = p → Fintype.card (s e).K = 2 ∧
      ∀ i, (s e).part i = q ∨ (s e).part i = r) ∧
    (∀ e, D.W e ≠ p → s e = (unchanged (D.W e)).map.system) ∧ T = D.divide s

theorem Input.divide_selected (h : Input k Γ ps [] D) (a : Fork k Γ p q r)
    (i : D.E) (o : D.W i = p)
    (m : q ∈ ps) (n : r ∈ ps) (u : q.size < p.size) (w : r.size < p.size)
    (s : ∀ e, System (D.W e)) (l : ∀ e, (s e).Legal k Γ)
    (z : ∀ e, D.W e = p → Fintype.card (s e).K = 2 ∧ ∀ j, (s e).part j = q ∨ (s e).part j = r)
    (b : ∀ e, D.W e ≠ p → s e = (unchanged (D.W e)).map.system) :
    let T := D.divide s
    ForkStep k Γ ps D T ∧ Input k Γ ps [] T ∧ Growth 2 D T ∧
      T.scalar = D.scalar ∧ T.potential < D.potential := by
  have v (e : D.E) : Fintype.card (s e).K ≤ 2 := by
    by_cases f : D.W e = p
    · exact (z e f).1.le
    rw [b e f]
    exact show Fintype.card Unit ≤ 2 by simp
  have y (e : D.E) (f : D.W e = p) :
      ∑ j, 3 ^ ((s e).part j).size < (3 : ℕ) ^ (D.W e).size :=
    fork_drop (s e) (z e f).2 (v e) (f.symm ▸ u) (f.symm ▸ w)
  refine ⟨⟨p,q,r,a,s,⟨i,o⟩,m,n,u,w,l,z,b,rfl⟩,h.divide s l ?_,
    divide_growth s v,expand_value s D.G l D.closed D.state,?_⟩
  · intro e j
    refine Or.inl ⟨?_,(h.all e).2⟩
    by_cases f : D.W e = p
    · rcases (z e f).2 j with a|a <;> simp [a,m,n]
    revert j
    rw [b e f]
    exact fun _ => (h.all e).1
  change (∑ e : Σ e, (s e).K, (3 : ℕ) ^ ((s e.1).part e.2).size) < _
  rw [Fintype.sum_sigma]
  refine Finset.sum_lt_sum ?_ ⟨i,Finset.mem_univ _,y i o⟩
  intro e _
  by_cases f : D.W e = p
  · exact (y e f).le
  change ∑ j : (s e).K, (3 : ℕ) ^ ((s e).part j).size ≤ 3 ^ (D.W e).size
  rw [b e f]
  change ∑ _ : Unit, (3 : ℕ) ^ (D.W e).size ≤ _
  rw [Fintype.sum_unique]

theorem Input.fork (h : Input k Γ ps [] D) (a : Fork k Γ p q r)
    (hg : Γ.over k) (t : Ready k Γ ps) (i : D.E) (o : D.W i = p)
    (m : q ∈ ps) (n : r ∈ ps) (u : q.size < p.size) (w : r.size < p.size) :
    ∃ T : Diagram X, ForkStep k Γ ps D T ∧ Input k Γ ps [] T ∧ Growth 2 D T ∧
      T.scalar = D.scalar ∧ T.potential < D.potential := by
  have g (e : D.E) : ∃ s : System (D.W e), s.Legal k Γ ∧
      (D.W e = p → Fintype.card s.K = 2 ∧ ∀ j, s.part j = q ∨ s.part j = r) ∧
      (D.W e ≠ p → s = (unchanged (D.W e)).map.system) := by
    by_cases b : D.W e = p
    · rw [b]
      obtain ⟨s,l,f,c⟩ := fork_exists a hg
      exact ⟨s,l,fun _ => ⟨c,f⟩,fun z => (z rfl).elim⟩
    exact ⟨_,unchanged_legal (t _ (h.all e).1),fun f => (b f).elim,fun _ => rfl⟩
  choose s l z b using g
  exact ⟨D.divide s,h.divide_selected a i o m n u w s l z b⟩

end Diagram
end Holant.Tower
