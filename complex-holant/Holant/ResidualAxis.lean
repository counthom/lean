import Holant.ResidualOrdered

/-!
# An individual operator on a varying tensor product

The coordinate index is a dependent function. A slot may be trivial,
and the empty product has its single coordinate as usual.
-/

namespace Holant.Residual
open Matrix Classical
noncomputable section

variable {A J : Type} {D : J → Type} [DecidableEq J]

def axis (i : J) (X : Sq (D i)) : Sq (∀ j, D j) :=
  of fun x y => if x = Function.update y i (x i) then X (x i) (y i) else 0

theorem axis_add (i : J) (X Y : Sq (D i)) : axis i (X + Y) = axis i X + axis i Y := by
  ext
  simp only [axis, of_apply, Matrix.add_apply]
  split <;> simp

theorem axis_smul (i : J) (z : ℂ) (X : Sq (D i)) : axis i (z • X) = z • axis i X := by
  ext
  simp only [axis, of_apply, Matrix.smul_apply]
  split <;> simp

theorem axis_zero (i : J) : axis i (0 : Sq (D i)) = 0 := by
  ext
  simp [axis]

variable [∀ j, DecidableEq (D j)]

theorem axis_single (i : J) (a b : D i) (x y : ∀ j, D j) :
    axis i (single a b 1) x y =
      if b = y i then if x = Function.update y i a then 1 else 0 else 0 := by
  by_cases hb : b = y i
  · subst b
    by_cases ha : x i = a
    · subst a
      simp [axis, single_apply]
    · have hne : x ≠ Function.update y i a := fun h =>
        ha (by rw [h, Function.update_self])
      simp [axis, single_apply, Ne.symm ha, hne]
  · simp [axis, single_apply, hb]

variable [Fintype J] [∀ j, Fintype (D j)]

theorem mul_axis_unit (L : Matrix A (∀ j, D j) ℂ) (i : J) (a b : D i)
    (k : A) (y : ∀ j, D j) :
    (L * axis i (single a b 1)) k y =
      if b = y i then L k (Function.update y i a) else 0 := by
  rw [mul_apply]
  by_cases hb : b = y i <;> simp [axis_single, hb]

omit [∀ j, DecidableEq (D j)] in
theorem axis_action (i : J) (X : Sq (D i)) (v : (∀ j, D j) → ℂ) (x : ∀ j, D j) :
    (axis i X *ᵥ v) x = ∑ a, X (x i) a * v (Function.update x i a) := by
  have he (y : ∀ j, D j) : x = Function.update y i (x i) ↔ y = Function.update x i (y i) := by
    constructor
    · intro h
      rw [h, Function.update_idem, Function.update_eq_self]
    · intro h
      rw [h, Function.update_idem, Function.update_eq_self]
  calc
    _ = ∑ y : ∀ j, D j, ∑ a, if y = Function.update x i a then X (x i) a * v y else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      change axis i X x y * v y = _
      rw [axis, of_apply, he, Finset.sum_eq_single (y i)]
      · split <;> simp
      · intro a _ ha
        exact ite_eq_right fun h => ha (by rw [h, Function.update_self])
      · simp
    _ = _ := by
      rw [Finset.sum_comm]
      simp

end
end Holant.Residual
