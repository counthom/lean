import Holant.ResidualCrossFrame

/-!
# Invertibility of the diagonal two-slot contraction

An invertible pair joins the two first factors. The private factors
carry the two unnormalized marginal matrices. The formula requires
neither positivity nor diagonal coordinates.
-/

namespace Holant.Residual
open Matrix Measurement
open scoped Kronecker ComplexOrder
noncomputable section

variable {D E F : Type}

/-- A pure pair on the first factors with two private spectators. -/
def pairMarginal (A : Sq D) (U : Sq E) (V : Sq F) : Sq ((D × E) × (D × F)) :=
  of fun i j => A i.1.1 i.2.1 * star (A j.1.1 j.2.1) * U i.1.2 j.1.2 * V i.2.2 j.2.2

theorem opposite_pair (A : Sq D) (U : Sq E) (V : Sq F) :
    opposite (pairMarginal A U V) = pairMarginal Aᵀ V U := by
  ext
  simp only [opposite, pairMarginal, submatrix_apply, Prod.swap, of_apply, transpose_apply]
  ring

variable [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]

theorem unit_kron {X : Sq D} {Y : Sq E} (hx : IsUnit X) (hy : IsUnit Y) :
    IsUnit (X ⊗ₖ Y) := by
  apply isUnit_of_mul_isUnit_left (y := X⁻¹ ⊗ₖ Y⁻¹)
  rw [← mul_kronecker_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hx),
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hy), one_kronecker_one]
  exact isUnit_one

variable [Fintype F]

theorem jointCross_pair (A : Sq D) (U : Sq E) (V : Sq F) :
    jointCross (pairMarginal A U V) (pairMarginal A U V) =
      (V * Vᴴ).trace • (swapFirst D E *
        (((A * Aᴴ) ⊗ₖ U) ⊗ₖ ((A * Aᴴ) ⊗ₖ Uᴴ))) := by
  ext ⟨⟨i, a⟩, ⟨j, b⟩⟩ ⟨⟨k, c⟩, ⟨l, d⟩⟩
  rw [jointCross, realigned_entry, swapFirst_mul]
  simp only [mul_apply, doubled, of_apply, conjTranspose_apply, pairMarginal, star_mul, star_star,
    Matrix.smul_apply, smul_eq_mul, trace, diag_apply, submatrix_apply, flipShared,
    Equiv.coe_fn_mk, id_eq, kroneckerMap_apply]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  simp only [← Fintype.sum_prod_type']
  let e : ((D × F) × (D × F)) ≃ (F × F × D × D) :=
    { toFun := fun z => (z.1.2, z.2.2, z.2.1, z.1.1)
      invFun := fun z => ((z.2.2.2, z.1), (z.2.2.1, z.2.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  apply Fintype.sum_equiv e
  intro z
  simp only [e, Equiv.coe_fn_mk]
  ring

theorem jointCross_pair_unit {A : Sq D} {U : Sq E} {V : Sq F}
    (ha : IsUnit A) (hu : IsUnit U) (hv : V ≠ 0) :
    IsUnit (jointCross (pairMarginal A U V) (pairMarginal A U V)) := by
  have hh : IsUnit (A * Aᴴ) := ha.mul ((isUnit_conjTranspose _).mpr ha)
  have he := unit_kron (unit_kron hh hu) (unit_kron hh ((isUnit_conjTranspose _).mpr hu))
  have hs : IsUnit (swapFirst D E) :=
    isUnit_of_mul_isUnit_left (y := swapFirst D E) (by rw [swapFirst_involution]; exact isUnit_one)
  have hc : (V * Vᴴ).trace ≠ 0 := mt trace_mul_conjTranspose_self_eq_zero_iff.mp hv
  rw [jointCross_pair, isUnit_iff_isUnit_det, det_smul]
  exact ((isUnit_iff_ne_zero.mpr hc).pow _).mul ((isUnit_iff_isUnit_det _).mp (hs.mul he))

end
end Holant.Residual
