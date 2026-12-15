import Holant.ResidualIntertwiners

/-!
# Recovering the pair ray from an arbitrary nonzero entry

All tensor coordinates except two are held fixed. An identity moving
the action between these two coordinates is an intertwining identity
for every such slice, including those which vanish.
-/

namespace Holant.Residual
open Matrix Classical Function
noncomputable section

variable {J : Type} {D : J → Type} [DecidableEq J]
  {i j : J} {v : (∀ j, D j) → ℂ} {x : ∀ j, D j}

def pairSlice (v : (∀ j, D j) → ℂ) (x : ∀ j, D j) (i j : J) : Matrix (D i) (D j) ℂ :=
  of fun a b => v (update (update x i a) j b)

def pairAt (v : (∀ j, D j) → ℂ) (x : ∀ j, D j) (i j : J) : Matrix (D i) (D j) ℂ :=
  (v x)⁻¹ • pairSlice v x i j

theorem pairSlice_self (v : (∀ j, D j) → ℂ) (x : ∀ j, D j) (i j : J) :
    pairSlice v x i j (x i) (x j) = v x := by simp [pairSlice]

theorem pairSlice_ne (hx : v x ≠ 0) : pairSlice v x i j ≠ 0 := by
  intro h
  exact hx (by rw [← pairSlice_self v x i j, h]; rfl)

variable [Fintype J] [∀ j, Fintype (D j)]

def Moves (v : (∀ j, D j) → ℂ) (i j : J) (X : Sq (D i)) (Y : Sq (D j)) : Prop :=
  axis i X *ᵥ v = axis j Y *ᵥ v

theorem slice_intertwines (hij : i ≠ j) (v : (∀ j, D j) → ℂ) (x : ∀ j, D j) :
    Intertwines (Moves v i j) (pairSlice v x i j) := by
  intro X Y hh
  ext a b
  have he := congrFun hh (update (update x i a) j b)
  rw [axis_action, axis_action] at he
  simp only [update_of_ne hij, update_self, update_idem,
    update_comm hij.symm _ _ (update x i a)] at he
  simp only [mul_apply, pairSlice, of_apply, transpose_apply]
  exact he.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

variable [∀ j, DecidableEq (D j)]

theorem pairAt_nonsingular (hij : i ≠ j) (hx : v x ≠ 0) (h : BothWays (Moves v i j)) :
    NonsingularPair (pairAt v x i j) := by
  obtain ⟨R, hr, hl⟩ := h.nonsingular (slice_intertwines hij v x) (pairSlice_ne hx)
  refine ⟨v x • R, ?_, ?_⟩
  · rw [pairAt, Matrix.smul_mul, Matrix.mul_smul, hr, inv_smul_smul₀ hx]
  · rw [pairAt, Matrix.smul_mul, Matrix.mul_smul, hl, smul_inv_smul₀ hx]

theorem replace_value (hij : i ≠ j) (hx : v x ≠ 0) (h : BothWays (Moves v i j))
    (y : ∀ j, D j) (a : D i) (b : D j) :
    v (update (update y i a) j b) =
      pairAt v x i j a b * v (update (update y i (x i)) j (x j)) := by
  let : Nonempty (D i) := ⟨x i⟩
  obtain ⟨c, hc⟩ := h.proportional (slice_intertwines hij v x)
    (slice_intertwines hij v y) (pairSlice_ne hx)
  change pairSlice v y i j a b = _ * pairSlice v y i j (x i) (x j)
  rw [hc, pairAt, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply,
    pairSlice_self, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

end
end Holant.Residual
