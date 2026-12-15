import Holant.ResidualPairBlock

/-!
# Matrix legs of a one-sector two-site marginal

The doubled matrix acts by contracting the second slot. In pair
coordinates every result has the same private factor on the first
slot. The partial trace is given by the identity contraction.
-/

namespace Holant.Residual
open Matrix Classical
open scoped Kronecker
noncomputable section

variable {A B D E F : Type} [Fintype B]

theorem partialLeft_act [DecidableEq B] (H : Sq (A × B)) :
    partialLeft H = Holant.act (doubled H) 1 := by
  ext
  simp [partialLeft, Holant.act, square, mulVec, dotProduct, Fintype.sum_prod_type, flat,
    doubled, Matrix.one_apply]

theorem partialLeft_other [Fintype A] [DecidableEq A] (Y : Sq B) (H : Sq (A × B)) :
    partialLeft ((1 ⊗ₖ Y) * H) = Holant.act (doubled H) Yᵀ := by
  ext
  simp [partialLeft, Holant.act, square, mulVec, dotProduct, Fintype.sum_prod_type, flat,
    doubled, Matrix.one_apply, mul_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable [Fintype D] [Fintype E]

theorem act_frames (L : Matrix A D ℂ) (R : Matrix B E ℂ) (H : Sq (D × E)) (Y : Sq B) :
    Holant.act (doubled (inFrames L R H)) Y =
      L * Holant.act (doubled H) (Rᵀ * Y * R.map star) * Lᴴ := by
  rw [doubled_frames, act_mul, act_mul, onMatrices, onMatrices,
    show (R ⊗ₖ R.map star)ᵀ = Rᵀ ⊗ₖ (R.map star)ᵀ from rfl,
    act_kron, act_kron, transpose_transpose]
  rfl

variable [Fintype F]

def fiber (V : Sq F) (Y : Sq (D × F)) : Sq D :=
  of fun i j => ∑ s, ∑ t, V s t * Y (i, s) (j, t)

omit [Fintype B] [Fintype D] in
theorem fiber_one [DecidableEq D] [DecidableEq F] (V : Sq F) :
    fiber V (1 : Sq (D × F)) = V.trace • (1 : Sq D) := by
  ext i j
  by_cases h : i = j <;> simp [h, fiber, trace, Matrix.one_apply]

omit [Fintype B] [Fintype E] in
theorem act_pair (M : Sq D) (U : Sq E) (V : Sq F) (Y : Sq (D × F)) :
    Holant.act (doubled (pairMarginal M U V)) Y = (M * fiber V Y * Mᴴ) ⊗ₖ U := by
  ext ⟨i, u⟩ ⟨j, v⟩
  simp only [Holant.act, square, of_apply, mulVec, dotProduct, flat, doubled,
    pairMarginal, kroneckerMap_apply, mul_apply, conjTranspose_apply, fiber]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Fintype.sum_prod_type']
  let e : ((D × F) × (D × F)) ≃ (D × D × F × F) :=
    { toFun := fun z => (z.2.1, z.1.1, z.1.2, z.2.2)
      invFun := fun z => ((z.2.1, z.2.2.1), (z.1, z.2.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  apply Fintype.sum_equiv e
  intro z
  simp only [e, Equiv.coe_fn_mk]
  ring

variable [Fintype A] {H : Sq (A × B)}

namespace PairBlock
variable (d : PairBlock H)

theorem leg (Y : Sq B) : ∃ K : Sq d.D,
    Holant.act (doubled H) Y = d.L * (K ⊗ₖ d.U) * d.Lᴴ := by
  refine ⟨d.M * fiber d.V (d.Rᵀ * Y * d.R.map star) * d.Mᴴ, ?_⟩
  conv_lhs => rw [d.eqn, act_frames, act_pair]

theorem marginal : partialLeft H =
    d.L * ((d.V.trace • (d.M * d.Mᴴ)) ⊗ₖ d.U) * d.Lᴴ := by
  conv_lhs => rw [d.eqn, partialLeft_act, act_frames, Matrix.mul_one, d.right.rightInverse,
    act_pair, fiber_one, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

theorem trace_ne [Nonempty A] [DecidableEq A] (hu : IsUnit (partialLeft H)) :
    d.V.trace ≠ 0 := by
  intro h
  apply hu.ne_zero
  rw [d.marginal, h, zero_smul, zero_kronecker, Matrix.mul_zero, Matrix.zero_mul]

end PairBlock
end
end Holant.Residual
