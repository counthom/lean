import Holant.MeasurementSpectator

/-!
# Partial trace by bending the partial exchange

No spare copy is necessary. A bend of the first-factor exchange replaces
that factor by its unnormalized trace times the identity. Applying this
operator on both sides of the realignment traces both first factors.
-/

namespace Holant.Measurement
open Matrix
open scoped Kronecker
noncomputable section

variable {D T : Type}

theorem uncouple_realigned (P : Super T T) : uncouple (realigned P) = P := rfl
theorem realigned_uncouple (P : Sq (T × T)) : realigned (uncouple P) = P := rfl

theorem realigned_injective : Function.Injective (realigned (A := T)) :=
  Function.LeftInverse.injective (g := uncouple) uncouple_realigned

theorem uncouple_injective : Function.Injective (uncouple (D := T)) :=
  Function.LeftInverse.injective (g := realigned) realigned_uncouple

variable [Fintype D]

def traceFirst : Sq (D × T) →ₗ[ℂ] Sq T where
  toFun X := of fun i j => ∑ a, X (a, i) (a, j)
  map_add' X Y := by ext; simp [Finset.sum_add_distrib]
  map_smul' z X := by ext; simp [Finset.mul_sum]

def traceFirstPair : Sq ((D × T) × (D × T)) →ₗ[ℂ] Sq (T × T) where
  toFun X := of fun i j => ∑ a, ∑ b, X ((a, i.1), (b, i.2)) ((a, j.1), (b, j.2))
  map_add' X Y := by ext; simp [Finset.sum_add_distrib]
  map_smul' z X := by ext; simp [Finset.mul_sum]

variable [DecidableEq D] [Fintype T] [DecidableEq T]

theorem bend_swap_left (M : Sq ((D × T) × (D × T))) (a b : D) (i j : T) (z) :
    (bend (swapFirst D T) * M) ((a, i), (b, j)) z =
      if a = b then ∑ c, M ((c, i), (c, j)) z else 0 := by
  by_cases h : a = b
  · subst b
    simp [mul_apply, bend, swapFirst, flipShared, one_apply, Fintype.sum_prod_type,
      ite_mul, ite_and]
  · simp [mul_apply, bend, swapFirst, flipShared, one_apply, h]

theorem bend_swap_right (M : Sq ((D × T) × (D × T))) (a b : D) (i j : T) (z) :
    (M * bend (swapFirst D T)) z ((a, i), (b, j)) =
      if a = b then ∑ c, M z ((c, i), (c, j)) else 0 := by
  by_cases h : a = b
  · subst b
    simp [mul_apply, bend, swapFirst, flipShared, one_apply, Fintype.sum_prod_type,
      mul_ite, ite_and]
  · simp [mul_apply, bend, swapFirst, flipShared, one_apply, h, Ne.symm h]

theorem bend_swap_act (X : Sq (D × T)) :
    act (bend (swapFirst D T)) X = (1 : Sq D) ⊗ₖ traceFirst X := by
  ext ⟨a, i⟩ ⟨b, j⟩
  change (bend (swapFirst D T) *ᵥ flat X) ((a, i), (b, j)) = _
  by_cases h : a = b
  · subst b
    simp [mulVec, dotProduct, flat, bend, swapFirst, flipShared, one_apply,
      Fintype.sum_prod_type, ite_mul, ite_and, traceFirst]
  · simp [mulVec, dotProduct, bend, swapFirst, flipShared, one_apply, h]

theorem pair_trace_bend (X : Sq ((D × T) × (D × T))) :
    realigned (bend (swapFirst D T) * uncouple X * bend (swapFirst D T)) =
      lifted D (traceFirstPair X) := by
  ext ⟨⟨a, i⟩, ⟨b, j⟩⟩ ⟨⟨c, k⟩, ⟨d, l⟩⟩
  rw [realigned_entry, Matrix.mul_assoc, bend_swap_left]
  simp only [bend_swap_right, lifted, liftBlock, of_apply, traceFirstPair,
    LinearMap.coe_mk, AddHom.coe_mk, uncouple]
  split_ifs <;> simp_all

theorem swapFirst_involution (D T : Type) [Fintype D] [DecidableEq D] [Fintype T]
    [DecidableEq T] : swapFirst D T * swapFirst D T = 1 := by
  rw [swapFirst_mul]
  rfl

theorem remove_swap (X : Sq (T × T)) :
    uncouple (swapFirst D T * lifted D X) = lifted D (uncouple X) := by
  apply realigned_injective
  rw [realigned_uncouple]
  have he := realigned_lifted D T (uncouple X)
  rw [realigned_uncouple] at he
  rw [← he, ← Matrix.mul_assoc, swapFirst_involution, Matrix.one_mul]

end
end Holant.Measurement
