import Holant.ResidualRoutes
import Mathlib.Logic.Equiv.Fintype

/-!
# Completing the sheet permutations for a prescribed closed walk

An alphabet consists of directed edge incidences, with reversal free
even at a loop. A cyclically reduced word gives partial bijections on
the positions of any number of consecutive copies. They can all be
extended, respecting reversal.
-/

namespace Holant.Residual.Cover
open Classical Equiv Function
noncomputable section

variable {A G X : Type}

structure Directions (A : Type) where
  rev : A → A
  involution : Involutive rev
  free : ∀ a, rev a ≠ a

def read [Group G] (ρ : A → G) : List A → G
  | [] => 1
  | a :: w => read ρ w * ρ a

theorem read_append [Group G] (ρ : A → G) (u v : List A) :
    read ρ (u ++ v) = read ρ v * read ρ u := by
  induction u with
  | nil => simp [read]
  | cons a u ih => rw [List.cons_append, read, ih, read, mul_assoc]

theorem read_single [Group G] (ρ : A → G) (a : A) : read ρ [a] = ρ a := by
  rw [read, read, one_mul]

theorem rotate [Group G] (g h : G) (m : ℕ) : (h * g) ^ m = 1 ↔ (g * h) ^ m = 1 := by
  have he : g * (h * g) ^ m = (g * h) ^ m * g := by
    induction m with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, ← mul_assoc, ih]
      simp only [mul_assoc]
  constructor
  · intro hm
    rw [hm, mul_one] at he
    exact mul_right_cancel (he.symm.trans (one_mul g).symm)
  · intro hm
    rw [hm, one_mul] at he
    exact mul_left_cancel (he.trans (mul_one g).symm)

namespace Directions
variable (d : Directions A)

/-- A finite record of removing a backtrack or rotating the starting
point. The final representative will be cyclically reduced. -/
inductive Reduces : List A → List A → Prop where
  | refl (w : List A) : Reduces w w
  | cancel (u v : List A) (a : A) : Reduces (u ++ a :: d.rev a :: v) (u ++ v)
  | turn (u v : List A) : Reduces (u ++ v) (v ++ u)
  | trans {u v w} : Reduces u v → Reduces v w → Reduces u w

theorem Reduces.powers [Group G] {d : Directions A} {u v : List A} (h : d.Reduces u v)
    {ρ : A → G} (hr : ∀ a, ρ (d.rev a) = (ρ a)⁻¹) (m : ℕ) :
    read ρ u ^ m = 1 ↔ read ρ v ^ m = 1 := by
  induction h with
  | refl => exact Iff.rfl
  | cancel u v a =>
    rw [read_append, read, read, hr, mul_assoc (read ρ v), inv_mul_cancel, mul_one, read_append]
  | turn u v => rw [read_append, read_append]; exact rotate _ _ _
  | trans _ _ h k => exact h.trans k

variable (f : Perm X) (label : X → A)

def requires (a : A) (x y : X) :=
  (label x = a ∧ y = f x) ∨ (label y = d.rev a ∧ x = f y)

theorem requires_reverse (a : A) (x y : X) :
    d.requires f label a x y ↔ d.requires f label (d.rev a) y x := by
  rw [requires, requires, d.involution, or_comm]

variable (h : ∀ x, label (f x) ≠ d.rev (label x))
include h

theorem unique (a : A) (x y z : X)
    (hy : d.requires f label a x y) (hz : d.requires f label a x z) : y = z := by
  rcases hy with ⟨hl, rfl⟩ | ⟨hl, rfl⟩ <;> rcases hz with ⟨hr, hr'⟩ | ⟨hr, hr'⟩
  · exact hr'.symm
  · exact (h z (by rw [← hr', hl, hr, d.involution])).elim
  · exact (h y (by rw [hr, hl, d.involution])).elim
  · exact f.injective hr'

variable [Finite X]

theorem extend (a : A) : ∃ p : Perm X, ∀ x y, d.requires f label a x y → p x = y := by
  let L := {w : X × X // d.requires f label a w.1 w.2}
  let l (w : L) := w.val.1
  let r (w : L) := w.val.2
  have hl : Injective l := by
    rintro ⟨⟨x, y⟩, hx⟩ ⟨⟨u, v⟩, hu⟩ he
    change x = u at he
    subst u
    exact Subtype.ext (Prod.ext rfl (d.unique f label h a _ _ _ hx hu))
  have hr : Injective r := by
    rintro ⟨⟨x, y⟩, hx⟩ ⟨⟨u, v⟩, hu⟩ he
    change y = v at he
    subst v
    exact Subtype.ext (Prod.ext (d.unique f label h (d.rev a) _ _ _
      ((d.requires_reverse _ _ _ _ _).mp hx) ((d.requires_reverse _ _ _ _ _).mp hu)) rfl)
  obtain ⟨p, hp⟩ := Perm.exists_extending_pair l r hl hr
  exact ⟨p, fun x y he => hp ⟨(x, y), he⟩⟩

theorem realize [Fintype A] :
    ∃ ρ : A → Perm X, (∀ a, ρ (d.rev a) = (ρ a)⁻¹) ∧ ∀ x, ρ (label x) x = f x := by
  choose p hp using d.extend f label h
  let rank := Fintype.equivFin A
  let ρ (a : A) := if rank a < rank (d.rev a) then p a else (p (d.rev a))⁻¹
  refine ⟨ρ, fun a => ?_, fun x => ?_⟩
  · have hn := d.free a
    rcases lt_or_gt_of_ne (show rank (d.rev a) ≠ rank a from fun he => hn (rank.injective he)) with
      hw | hw
    · simp [ρ, d.involution a, hw, hw.asymm]
    · simp [ρ, d.involution a, hw, hw.asymm]
  · unfold ρ
    split
    · exact hp _ _ _ (Or.inl ⟨rfl, rfl⟩)
    · apply (p (d.rev (label x))).injective
      rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
      exact (hp _ _ _ (Or.inr ⟨(d.involution _).symm, rfl⟩)).symm

end Directions
end
end Holant.Residual.Cover
