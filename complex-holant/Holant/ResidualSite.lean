import Holant.ResidualDarts

/-!
# Viewing a tensor from each of its sites

The other sites are indexed by the complement of the chosen site.
Transfers to an individual neighbour are equivalent to equality of
the corresponding physical actions on the entire tensor.
-/

namespace Holant.Residual
open Matrix Classical Function
open scoped Kronecker
noncomputable section

variable {I : Type} {V : I → Type} [DecidableEq I]

abbrev Neighbour (i : I) := {j : I // j ≠ i}
abbrev Others (V : I → Type) (i : I) (j : Neighbour i) := V j.val

def putSite (i : I) (a : V i) (z : ∀ j, Others V i j) : ∀ j, V j :=
  fun j => if h : j = i then cast (congrArg V h.symm) a else z ⟨j, h⟩

def rowAt (v : (∀ i, V i) → ℂ) (i : I) : Matrix (V i) (∀ j, Others V i j) ℂ :=
  of fun a z => v (putSite i a z)

theorem putSite_all (i : I) (x : ∀ j, V j) :
    putSite i (x i) (fun j => x j.val) = x := by
  funext j
  by_cases he : j = i
  · subst j; simp [putSite]
  · simp [putSite, he]

theorem putSite_update (i : I) (a : V i) (z : ∀ j, Others V i j) (b : V i) :
    update (putSite i a z) i b = putSite i b z := by
  funext j
  by_cases he : j = i
  · subst j; simp [putSite]
  · simp [putSite, he]

theorem putSite_other (i : I) (a : V i) (z : ∀ j, Others V i j) (j : Neighbour i) (b : V j.val) :
    update (putSite i a z) j.val b = putSite i a (update z j b) := by
  funext k
  by_cases he : k = i
  · subst k; simp [putSite, j.property.symm]
  by_cases hk : k = j.val
  · subst k; simp [putSite, j.property]
  · have hh : (⟨k, he⟩ : Neighbour i) ≠ j := fun h => hk (congrArg Subtype.val h)
    simp [putSite, he, hk, hh]

theorem rowAt_ne {v : (∀ i, V i) → ℂ} (hv : v ≠ 0) (i : I) : rowAt v i ≠ 0 := by
  intro he
  apply hv
  funext x
  have hh := congrArg (fun M => M (x i) (fun j => x j.val)) he
  simpa only [rowAt, of_apply, putSite_all, Matrix.zero_apply, Pi.zero_apply] using hh

variable [Fintype I] [∀ i, Fintype (V i)]

theorem move_at_iff (v : (∀ i, V i) → ℂ) (i : I) (j : Neighbour i) (X : Sq (V i)) (Y : Sq (V j.val)) :
    Moves v i j.val X Y ↔ ∀ a z,
      (X * rowAt v i) a z = ∑ u, Y (z j) u * rowAt v i a (update z j u) := by
  have he (a : V i) (z : ∀ k, Others V i k) :
      (axis i X *ᵥ v) (putSite i a z) = (X * rowAt v i) a z := by
    rw [axis_action, mul_apply]
    have hx : putSite i a z i = a := by simp [putSite]
    simp only [hx, putSite_update, rowAt, of_apply]
  have hh (a : V i) (z : ∀ k, Others V i k) :
      (axis j.val Y *ᵥ v) (putSite i a z) = ∑ u, Y (z j) u * rowAt v i a (update z j u) := by
    rw [axis_action]
    have hx : putSite i a z j.val = z j := by simp [putSite, j.property]
    rw [hx]
    apply Finset.sum_congr rfl
    intro b _
    rw [putSite_other i a z j b]
    rfl
  constructor
  · intro hm a z
    rw [← he, ← hh, show axis i X *ᵥ v = _ from hm]
  · intro hm
    funext x
    rw [← putSite_all i x, he, hh, hm]

theorem toSlot_moves (v : (∀ i, V i) → ℂ) (i : I) (j : Neighbour i) (X : Sq (V i)) :
    ToSlot (rowAt v i) j X ↔ ∃ Y, Moves v i j.val X Y :=
  exists_congr fun Y => (move_at_iff v i j X Y).symm

end
end Holant.Residual
