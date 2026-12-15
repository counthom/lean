import Holant.RepeatedMarks

/-!
# Coordinating all named copies simultaneously

Each site can be opened individually by a legal permutation.
Nonconstant atomic coordinates of two such sites are disjoint, since
the two site coordinates can vary independently. Count the remaining
constant coordinates using the dimension of the repeated bundle.
-/

noncomputable section
namespace Holant.Layout
open Classical Measurement
variable {X A B D J : Type} {a : Bundle A} {b : Bundle D} {m : Mark X} {e : A ≃ (J → D)}

theorem repeated_dual (r : Repeated b a) : Repeated b.dual a.dual := by
  induction r with
  | empty => exact .empty
  | single => exact .single
  | pair _ _ h g => exact .pair h g

theorem sites_side (s : Sites b a e) (u : Bool) : Sites (b.side u) (a.side u) e := by
  cases u
  · refine ⟨repeated_dual s.repeated,fun i => ?_⟩
    obtain ⟨B,c,f,r,p,h,t⟩ := s.split i
    exact ⟨B,c.dual,f,repeated_dual r,perm_dual p,h,t⟩
  exact s

theorem site_le (s : Sites b a e) (i : J) :
    marks b (fun x => e x i) ≤ marks a id := by
  obtain ⟨B,c,f,r,p,h,t⟩ := s.split i
  rw [← Layout.perm p id]
  change _ ≤ marks b (fun x => (f x).1) + marks c (fun x => (f x).2)
  simp_rw [h]
  exact Multiset.le_add_right _ _

theorem site_shared {m : Mark A} {i j : J} (u : i ≠ j)
    (h : m ∈ marks b (fun x => e x i)) (g : m ∈ marks b (fun x => e x j)) :
    m.Fixed := by
  intro x y
  let z := e.symm (Function.update (e x) j (e y j))
  exact (Mark.depends _ h x z (by simp [z,u])).trans (Mark.depends _ g z y (by simp [z]))

variable [Fintype J] [Nonempty J]

theorem site_marks_id (s : Sites b a e) (d : 1 < Nat.card D) :
    marks a id = ∑ i, marks b (fun x => e x i) := by
  let f (i : J) := fun x => e x i
  have onto (i : J) : Function.Surjective (f i) :=
    fun y => ⟨e.symm (fun _ => y),by simp [f]⟩
  obtain ⟨n,h,q⟩ := repeated_counts s.repeated
  have t : n = Fintype.card J := by
    apply Nat.pow_right_injective d
    exact h.symm.trans ((Nat.card_congr e).trans (by rw [Nat.card_fun,Nat.card_eq_fintype_card (α := J)]))
  subst n
  let i₀ := Classical.arbitrary J
  obtain ⟨l,r⟩ := q id (f i₀) Function.surjective_id (onto i₀)
  symm
  apply Multiset.eq_of_le_of_card_le
  · apply Multiset.le_iff_count.mpr
    intro m
    rw [Multiset.count_sum']
    by_cases v : m.Fixed
    · rw [r m v]
      have g (i : J) : (marks b (f i)).count m = (marks b (f i₀)).count m :=
        v.count b (onto i) (onto i₀)
      change (∑ i, (marks b (f i)).count m) ≤ _
      simp only [g,Finset.sum_const,Finset.card_univ,smul_eq_mul,le_refl]
    by_cases w : ∃ i, m ∈ marks b (f i)
    · obtain ⟨i,u⟩ := w
      rw [Fintype.sum_eq_single i]
      · exact Multiset.count_le_of_le m (site_le s i)
      intro j hj
      exact Multiset.count_eq_zero.mpr (fun z => v (site_shared hj z u))
    push Not at w
    exact le_of_eq_of_le (Finset.sum_eq_zero (fun i _ => Multiset.count_eq_zero.mpr (w i)))
      (Nat.zero_le _)
  rw [Multiset.card_sum]
  have g (i : J) : (marks a id).card = Fintype.card J * (marks b (f i)).card :=
    (q id (f i) Function.surjective_id (onto i)).1
  have u (i : J) : (marks b (f i)).card = (marks b (f i₀)).card :=
    Nat.eq_of_mul_eq_mul_left Fintype.card_pos ((g i).symm.trans l)
  change _ ≤ ∑ i, (marks b (f i)).card
  simp only [u,Finset.sum_const,Finset.card_univ,smul_eq_mul,l,le_refl]

theorem site_marks (s : Sites b a e) (d : 1 < Nat.card D) (f : X → A) :
    marks a f = ∑ i, marks b (fun x => e (f x) i) := by
  let q := Packing.choose (fun _ : J => b)
  obtain ⟨r,p,h⟩ := match_marks ((site_marks_id s d).trans (q.law e).symm)
  have g := Layout.perm p f
  simp only [id_eq] at h
  simp_rw [h] at g
  exact g.symm.trans (q.law (fun x => e (f x)))

end Holant.Layout
