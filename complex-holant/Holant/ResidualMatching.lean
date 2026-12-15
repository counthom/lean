import Holant.ResidualPairSlices

/-!
# Factoring the entire tensor into nonsingular pairs

Choose one endpoint of each pair. The normalized pair at any nonzero
entry gives the multiplicative change when the two coordinates are
replaced. Iterating over the chosen endpoints gives the formula at all
entries, including zeros.
-/

namespace Holant.Residual
open Matrix Classical Function
noncomputable section

variable {J : Type} {D : J → Type} [DecidableEq J]

structure Matching (rev : J → J) (s : Finset J) : Prop where
  flip : ∀ i, rev (rev i) = i
  distinct : ∀ i, i ≠ rev i
  choose : ∀ i, i ∈ s ↔ rev i ∉ s

def assemble (rev : J → J) (x y : ∀ j, D j) (t : Finset J) : ∀ j, D j :=
  fun i => if i ∈ t ∨ rev i ∈ t then y i else x i

namespace Matching
variable {rev : J → J} {s : Finset J} (h : Matching rev s) (x y : ∀ j, D j)
include h

theorem assemble_full : assemble rev x y s = y := by
  funext i
  have hh : i ∈ s ∨ rev i ∈ s := by
    by_cases hi : rev i ∈ s
    · exact Or.inr hi
    · exact Or.inl ((h.choose i).mpr hi)
  exact ite_eq_left hh

theorem assemble_step (i : J) (t : Finset J) :
    assemble rev x y (insert i t) = update (update (assemble rev x y t) i (y i)) (rev i) (y (rev i)) := by
  funext j
  by_cases he : j = i
  · subst j
    simp [assemble, h.distinct i]
  by_cases hr : j = rev i
  · subst j
    simp [assemble, h.flip]
  have hn : rev j ≠ i := fun e => hr (by rw [← h.flip j, e])
  simp [assemble, he, hr, hn]

theorem assemble_initial {i : J} {t : Finset J} (hi : i ∈ s) (ht : t ⊆ s) (hn : i ∉ t) :
    update (update (assemble rev x y t) i (x i)) (rev i) (x (rev i)) = assemble rev x y t := by
  have hr : rev i ∉ t := fun e => (h.choose i).mp hi (ht e)
  have he : assemble rev x y t i = x i := by simp [assemble, hn, hr]
  have he' : assemble rev x y t (rev i) = x (rev i) := by simp [assemble, h.flip, hn, hr]
  rw [← he, update_eq_self, ← he', update_eq_self]

variable [Fintype J] [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  {v : (∀ j, D j) → ℂ} {x : ∀ j, D j}
  (hx : v x ≠ 0) (hm : ∀ i ∈ s, BothWays (Moves v i (rev i)))
include hx hm

theorem assemble_value {t : Finset J} (ht : t ⊆ s) :
    v (assemble rev x y t) = v x * ∏ i ∈ t, pairAt v x i (rev i) (y i) (y (rev i)) := by
  induction t using Finset.induction_on with
  | empty => rw [show assemble rev x y ∅ = x by funext j; simp [assemble], Finset.prod_empty, mul_one]
  | @insert i t hn ih =>
    obtain ⟨hi, ht⟩ := Finset.insert_subset_iff.mp ht
    rw [h.assemble_step, replace_value (h.distinct i) hx (hm i hi),
      h.assemble_initial x y hi ht hn, ih ht, Finset.prod_insert hn, mul_left_comm]

theorem tensor_product :
    v y = v x * ∏ i ∈ s, pairAt v x i (rev i) (y i) (y (rev i)) := by
  simpa only [h.assemble_full] using h.assemble_value y hx hm (Finset.Subset.refl s)

theorem nonsingular (i : J) (hi : i ∈ s) : NonsingularPair (pairAt v x i (rev i)) :=
  pairAt_nonsingular (h.distinct i) hx (hm i hi)

end Matching
end
end Holant.Residual
