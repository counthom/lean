import Holant.ResidualGluing

/-!
# Frontier actions before and after a join

One selected site on the left has index type `P`. All its remaining
spectators are grouped in `A`. Every site on the right retains its own
coordinates. The ordinary slot theorem therefore applies directly.
-/

namespace Holant.Residual.Join
open Matrix Classical Function
open scoped Kronecker
noncomputable section

variable {A D P J : Type} {V : J → Type}

abbrev At (A : Type) (V : J → Type) : Option J → Type
  | none => A
  | some j => V j

instance [Fintype A] [∀ j, Fintype (V j)] (j : Option J) : Fintype (At A V j) :=
  match j with
  | none => (inferInstance : Fintype A)
  | some k => (inferInstance : Fintype (V k))

def fill (a : A) (v : ∀ j, V j) : ∀ j, At A V j
  | none => a
  | some j => v j

def rest (z : ∀ j, At A V j) : ∀ j, V j := fun j => z (some j)

theorem fill_rest (z : ∀ j, At A V j) : fill (z none) (rest z) = z := by
  funext j
  cases j <;> rfl

variable [DecidableEq J] [Fintype J]

def far (J : Type) [DecidableEq J] [Fintype J] : Finset (Option J) := Finset.univ.erase none

def select (A : Type) (V : J → Type) : Slice (At A V) (far J) ≃ (∀ j, V j) where
  toFun z j := z ⟨some j, by simp [far]⟩
  invFun v
    | ⟨none, h⟩ => (by simp [far] at h)
    | ⟨some j, _⟩ => v j
  left_inv z := by
    funext j
    rcases j with ⟨_ | j, hj⟩
    · simp [far] at hj
    · rfl
  right_inv _ := rfl

theorem replace_far (z : ∀ j, At A V j) (v : Slice (At A V) (far J)) :
    replacePart (far J) z v = fill (z none) (select A V v) := by
  funext j
  cases j <;> simp [replacePart, fill, far]
  rfl

omit [Fintype J] in
theorem replace_site (z : ∀ j, At A V j) (j : J) (a : V j) :
    update z (some j) a = fill (z none) (update (rest z) j a) := by
  funext k
  rcases k with _ | k
  · simp [fill]
  · by_cases he : k = j
    · subst k; simp [fill]
    · simp [fill, he, rest]

def row (Z : Matrix (P × A) (∀ j, V j) ℂ) : Matrix P (∀ j, At A V j) ℂ :=
  of fun p z => Z (p, z none) (rest z)

variable [Fintype A] [DecidableEq A] [Fintype P] [∀ j, Fintype (V j)]

omit [DecidableEq J] [Fintype J] [∀ j, Fintype (V j)] in
theorem row_action (Z : Matrix (P × A) (∀ j, V j) ℂ) (X : Sq P) (p : P)
    (z : ∀ j, At A V j) :
    (X * row Z) p z = ((X ⊗ₖ (1 : Sq A)) * Z) (p, z none) (rest z) :=
  flatten_action Z X p (z none) (rest z)

theorem through_far (Z : Matrix (P × A) (∀ j, V j) ℂ) (X : Sq P) :
    Through (row Z) (far J) X ↔
      ∃ Y : Sq (∀ j, V j), (X ⊗ₖ (1 : Sq A)) * Z = Z * Yᵀ := by
  constructor
  · rintro ⟨Y, he⟩
    refine ⟨Y.submatrix (select A V).symm (select A V).symm, ?_⟩
    ext ⟨p, a⟩ v
    have hh := he p (fill a v)
    rw [row_action] at hh
    refine hh.trans ?_
    rw [mul_apply]
    apply Fintype.sum_equiv (select A V)
    intro w
    rw [replace_far, transpose_apply, submatrix_apply, Equiv.symm_apply_apply]
    change Y _ w * Z _ _ = Z _ _ * Y ((select A V).symm (select A V (view (far J) (fill a v)))) w
    rw [Equiv.symm_apply_apply, mul_comm]
    rfl
  · rintro ⟨Y, he⟩
    refine ⟨Y.submatrix (select A V) (select A V), fun p z => ?_⟩
    rw [row_action, he, mul_apply]
    symm
    apply Fintype.sum_equiv (select A V)
    intro w
    rw [replace_far, mul_comm]
    rfl

theorem to_far_site (Z : Matrix (P × A) (∀ j, V j) ℂ) (j : J) (X : Sq P) :
    ToSlot (row Z) (some j) X ↔
      ∃ Y : Sq (V j), (X ⊗ₖ (1 : Sq A)) * Z = Z * (axis j Y)ᵀ := by
  have formula (Y : Sq (V j)) (p : P) (a : A) (v : ∀ j, V j) :
      (Z * (axis j Y)ᵀ) (p, a) v = ∑ u, Y (v j) u * Z (p, a) (update v j u) := by
    rw [← transpose_apply (Z * (axis j Y)ᵀ), transpose_mul, transpose_transpose]
    exact axis_action j Y (fun w => Z (p, a) w) v
  constructor
  · rintro ⟨Y, he⟩
    refine ⟨Y, ?_⟩
    ext ⟨p, a⟩ v
    have hh := he p (fill a v)
    rw [row_action] at hh
    rw [formula]
    refine hh.trans ?_
    apply Finset.sum_congr rfl
    intro w _
    exact congrArg (fun u => Y (v j) w * row Z p u) (replace_site (fill a v) j w)
  · rintro ⟨Y, he⟩
    refine ⟨Y, fun p z => ?_⟩
    rw [row_action, he, formula]
    apply Finset.sum_congr rfl
    intro w _
    exact congrArg (fun u => Y (rest z j) w * row Z p u) (replace_site z j w).symm

variable [Fintype D] [DecidableEq D] {L : Matrix (P × A) D ℂ} {R : Matrix (∀ j, V j) D ℂ}

omit [DecidableEq D] in
theorem toSlot_matrix (j : J) (K : Sq D) :
    ToSlot Rᵀ j K ↔ ∃ Y : Sq (V j), axis j Y * R = R * Kᵀ := by
  apply exists_congr
  intro Y
  have he (z : ∀ j, V j) (d : D) : (axis j Y * R) z d =
      ∑ u, Y (z j) u * Rᵀ d (update z j u) := axis_action _ _ (fun x => R x d) _
  constructor
  · intro h
    ext z d
    rw [he, ← h, ← transpose_apply (R * _), transpose_mul, transpose_transpose]
  · intro h d z
    rw [← he, h, ← transpose_apply (R * _), transpose_mul, transpose_transpose]

theorem row_full [DecidableEq P] (hr : ColumnFull R) :
    IsUnit (row (L * Rᵀ) * (row (L * Rᵀ))ᴴ) ↔ IsUnit (flatten L * (flatten L)ᴴ) := by
  rw [← preserves hr, row_full_iff, row_full_iff]
  constructor
  · intro hi X Y he
    apply hi
    ext p z
    exact congrArg (fun M => M p (z none, rest z)) he
  · intro hi X Y he
    apply hi
    ext p ⟨a, z⟩
    exact congrArg (fun M => M p (fill a z)) he

/-- All right sites together realize exactly the old shared action. -/
theorem whole (hl : ColumnFull L) (hr : ColumnFull R) (X : Sq P) :
    Through (row (L * Rᵀ)) (far J) X ↔
      ∃ K : Sq D, (X ⊗ₖ (1 : Sq A)) * L = L * K := by
  rw [through_far, hl.whole hr]

/-- At a single right site the old wire action must also lie in the
corresponding factor on that side. -/
theorem one (hl : ColumnFull L) (hr : ColumnFull R) (X : Sq P) (j : J) :
    ToSlot (row (L * Rᵀ)) (some j) X ↔
      ∃ K : Sq D, (X ⊗ₖ (1 : Sq A)) * L = L * K ∧ ToSlot Rᵀ j K := by
  rw [to_far_site]
  constructor
  · rintro ⟨Y, he⟩
    obtain ⟨K, ⟨hx, hy⟩, _⟩ := (hl.glue hr _ _).mp he
    exact ⟨K, hx, (toSlot_matrix _ _).mpr ⟨Y, hy⟩⟩
  · rintro ⟨K, hx, hk⟩
    obtain ⟨Y, hy⟩ := (toSlot_matrix _ _).mp hk
    exact ⟨Y, (hl.glue hr _ _).mpr ⟨K, ⟨hx, hy⟩, fun M hm => hl.cancel (hm.1.symm.trans hx)⟩⟩

end
end Holant.Residual.Join
