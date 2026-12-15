import Holant.ResidualAssembly

/-!
# Grouping a chosen slot with an arbitrary subset of the others

All coordinate sets can differ. The explicit maps below separate a
tuple into one slot, a selected subset, and its remaining coordinates.
The empty set and the full set are included.
-/

namespace Holant.Residual
open Matrix Classical
noncomputable section

variable {J : Type} {V : J → Type} [DecidableEq J]

abbrev Slice (V : J → Type) (s : Finset J) := ∀ j : s, V j
abbrev Rest (V : J → Type) (s : Finset J) := ∀ j : {i // i ∉ s}, V j

def view (s : Finset J) (z : ∀ j, V j) : Slice V s := fun j => z j

def replacePart (s : Finset J) (z : ∀ j, V j) (u : Slice V s) : ∀ j, V j :=
  fun j => if h : j ∈ s then u ⟨j, h⟩ else z j

def allCoordinates (V : J → Type) [Fintype J] : (∀ j, V j) ≃ Slice V Finset.univ where
  toFun := view Finset.univ
  invFun u j := u ⟨j, Finset.mem_univ _⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem replace_all [Fintype J] (z : ∀ j, V j) (u : Slice V Finset.univ) :
    replacePart Finset.univ z u = (allCoordinates V).symm u := by
  ext i
  simp [replacePart, allCoordinates]
  rfl

variable {s : Finset J} {i : J} (hi : i ∉ s)

def unpack (V : J → Type) {i : J} {s : Finset J} (hi : i ∉ s) :
    Slice V (insert i s) ≃ V i × Slice V s where
  toFun u := (u ⟨i, Finset.mem_insert_self _ _⟩,
    fun j => u ⟨j, Finset.mem_insert_of_mem j.property⟩)
  invFun p j := if h : j.val = i then cast (congrArg V h.symm) p.1
    else p.2 ⟨j, (Finset.mem_insert.mp j.property).resolve_left h⟩
  left_inv u := by
    funext ⟨j, hj⟩
    by_cases h : j = i
    · subst j; simp
    · simp [h]
  right_inv p := by
    apply Prod.ext
    · simp
    · funext ⟨j, hj⟩
      have h : j ≠ i := by rintro rfl; exact hi hj
      simp [h]

def joinAt (i : J) (s : Finset J) (a : V i) (u : Slice V s) (r : Rest V (insert i s)) :
    ∀ j, V j := fun j => if h : j = i then cast (congrArg V h.symm) a else
      if h' : j ∈ s then u ⟨j, h'⟩ else r ⟨j, by simp [h, h']⟩

variable (a : V i) (u : Slice V s) (r : Rest V (insert i s))

theorem joinAt_self : joinAt i s a u r i = a := by simp [joinAt]

theorem joinAt_rest (j : J) (hj : j ∉ insert i s) :
    joinAt i s a u r j = r ⟨j, hj⟩ := by
  have he : j ≠ i ∧ j ∉ s := by simpa using hj
  simp [joinAt, he.1, he.2]

theorem joinAt_update (b : V i) :
    Function.update (joinAt i s a u r) i b = joinAt i s b u r := by
  funext j
  by_cases he : j = i
  · subst j; simp [joinAt_self]
  · simp [joinAt, he]

include hi

theorem joinAt_part : view s (joinAt i s a u r) = u := by
  funext ⟨j, hj⟩
  have he : j ≠ i := by rintro rfl; exact hi hj
  simp [view, joinAt, he, hj]

theorem joinAt_change (v : Slice V s) :
    replacePart s (joinAt i s a u r) v = joinAt i s a v r := by
  funext j
  by_cases he : j = i
  · subst j; simp [replacePart, hi, joinAt_self]
  · by_cases hj : j ∈ s <;> simp [replacePart, joinAt, he, hj]

theorem joinAt_both : unpack V hi (view (insert i s) (joinAt i s a u r)) = (a, u) := by
  exact Prod.ext (joinAt_self a u r) (joinAt_part hi a u r)

theorem joinAt_change_both (v : Slice V (insert i s)) :
    replacePart (insert i s) (joinAt i s a u r) v =
      joinAt i s (unpack V hi v).1 (unpack V hi v).2 r := by
  funext j
  by_cases he : j = i
  · subst j; simp [replacePart, joinAt_self, unpack]
  · by_cases hj : j ∈ s <;> simp [replacePart, joinAt, he, hj, unpack]

def coordinatesAt (V : J → Type) {i : J} {s : Finset J} (hi : i ∉ s) :
    (V i × Slice V s) × Rest V (insert i s) ≃ (∀ j, V j) where
  toFun x := joinAt i s x.1.1 x.1.2 x.2
  invFun z := ((z i, view s z), fun j => z j)
  left_inv x := Prod.ext (Prod.ext (joinAt_self _ _ _) (joinAt_part hi _ _ _))
    (funext fun j => joinAt_rest _ _ _ _ j.property)
  right_inv z := by
    funext j
    by_cases h : j = i
    · subst j; exact joinAt_self _ _ _
    · by_cases hj : j ∈ s <;> simp [joinAt, view, h, hj]

end
end Holant.Residual
