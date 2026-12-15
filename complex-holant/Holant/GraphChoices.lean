import Holant.GraphValue

/-!
# Inactive words and unmatched sectors have zero contribution
-/

open Matrix
noncomputable section
namespace Holant.Layout

variable {A : Type} [Fintype A] [DecidableEq A]

theorem Sectors.column (s : Sectors A) (i : s.I) (b : Bool) (x : s.V i) (j : A) :
    s.target i b j x = (1 : Sq A) j (s.index ⟨i,x⟩) := by
  cases b <;> simp [target,E,bar.entry,one_apply]

namespace Network
open Classical Replica Residual
variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k k' : Subfield ℂ} {Γ : Menu} {x y : Data R N}

abbrev indexType (R : E → Edge) (e : E) := Σ s, (R e).sectors.V s

def atPort (t : Choice N) (p : Incidence R N) :=
  (N p.1).sector (t p.1) p.2

abbrev Config (t : Choice N) := ∀ i j, letter R N i (t i) j

namespace Closed
variable (c : Closed R N)

def chosen (t : Choice N) := c.byEdge (D := fun e => (R e).sectors.I) (atPort t)
def entry (t : Choice N) (z : Config t) :=
  c.byEdge (D := indexType R) (fun p => ⟨atPort t p,z p.1 p.2⟩)

def Match (t : Choice N) := ∀ e, c.chosen t (e,true) = c.chosen t (e,false)
def Admissible (y : Data R N) (t : Choice N) :=
  c.Match t ∧ ∀ i, row R N y i (t i) ≠ 0

omit [Fintype E] [Fintype X] in
theorem sector (t : Choice N) (z : Config t) (u : E × Bool) :
    (c.entry t z u).1 = c.chosen t u := by
  obtain ⟨p,rfl⟩ := c.surjective u
  erw [entry,chosen,byEdge_apply,byEdge_apply]

omit [Fintype E] [Fintype X] in
theorem column (t : Choice N) (z : Config t) (u : E × Bool) (r : (R u.1).port.ι) :
    c.profile (vectors (fun i => target R N i (t i)) z) u r =
      (1 : Sq (R u.1).port.ι) r ((R u.1).sectors.index (c.entry t z u)) := by
  obtain ⟨⟨i,j⟩,rfl⟩ := c.surjective u
  rw [entry,profile,byEdge_apply,byEdge_apply]
  exact (R ((N i).edge j)).sectors.column _ _ _ _

omit [Fintype E] [Fintype X] in
theorem pair_entry (t : Choice N) (z : Config t) (e : E) :
    c.profile (vectors (fun i => target R N i (t i)) z) (e,true) ⬝ᵥ
      c.profile (vectors (fun i => target R N i (t i)) z) (e,false) =
      delta (c.entry t z (e,true)) (c.entry t z (e,false)) := by
  simp only [dotProduct,c.column]
  let a := c.entry t z (e,true)
  let b := c.entry t z (e,false)
  by_cases h : a = b
  · change (∑ i, (1 : Sq _) i ((R e).sectors.index a) * (1 : Sq _) i ((R e).sectors.index b)) =
      delta a b
    simp [h,delta,one_apply]
  change (∑ i, (1 : Sq _) i ((R e).sectors.index a) * (1 : Sq _) i ((R e).sectors.index b)) =
    delta a b
  simp [one_apply,delta,h,Ne.symm h]

theorem coordinates (y : Data R N) (t : Choice N) :
    numerical y t =
      ∑ z : Config t, (∏ i, row R N y i (t i) (z i)) *
        ∏ e, delta (c.entry t z (e,true)) (c.entry t z (e,false)) := by
  rw [numerical]
  unfold full
  rw [c.expand]
  simp only [bonds,c.pair_entry]

theorem zero_of_mismatch (t : Choice N) (h : ¬c.Match t) (y : Data R N) :
    numerical y t = 0 := by
  obtain ⟨e,he⟩ := not_forall.mp h
  rw [c.coordinates]
  refine Finset.sum_eq_zero fun z _ => mul_eq_zero_of_right _ ?_
  refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
  have hn : c.entry t z (e,true) ≠ c.entry t z (e,false) := by
    intro eq
    apply he
    rw [← c.sector t z,← c.sector t z,eq]
  simp [delta,hn]

theorem zero_of_invalid (t : Choice N) (h : ¬ c.Admissible y t) : numerical y t = 0 := by
  by_cases e : c.Match t
  · obtain ⟨i,f⟩ := not_forall.mp (fun r => h ⟨e,r⟩)
    rw [c.coordinates]
    refine Finset.sum_eq_zero fun z _ => mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i) ?_) _
    rw [not_ne_iff.mp f]
    rfl
  exact c.zero_of_mismatch t e y

end Closed

theorem Minimum.zero (h : Minimum k k' Γ R N x y) (c : Closed R N) (t : Choice N)
    (e : ¬ c.Admissible y t) : Network.value x t = 0 := by
  rw [← h.value c t]
  exact c.zero_of_invalid t e

end Network
end Holant.Layout
