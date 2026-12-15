import Holant.ResidualValuedBasis

/-!
# A common frame for every closed transport at a state

Take the sum of all column images of the finitely generated return
algebra. This lattice contains the standard coordinate vectors and is
invariant under all returns. The inverse matrices are integral by the
adjugate formula.
-/

namespace Holant.Residual
open Matrix Classical Module Submodule
noncomputable section

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D]
  {O : ValuationSubring K} {M N : Matrix D D K}

/-- Integral matrix entries with determinant one. -/
structure Unimodular (O : ValuationSubring K) (M : Matrix D D K) : Prop where
  entry : ∀ i j, M i j ∈ O
  det : M.det = 1

namespace Unimodular

theorem unit (h : Unimodular O M) : IsUnit M :=
  (isUnit_iff_isUnit_det _).mpr (by rw [h.det]; exact isUnit_one)

theorem mul (h : Unimodular O M) (g : Unimodular O N) : Unimodular O (M * N) where
  entry i j := by
    rw [mul_apply]
    exact sum_mem fun k _ => O.mul_mem _ _ (h.entry _ _) (g.entry _ _)
  det := by rw [det_mul, h.det, g.det, mul_one]

theorem inv (h : Unimodular O M) : Unimodular O M⁻¹ where
  entry i j := by
    have he : M⁻¹ = M.adjugate :=
      inv_eq_right_inv (by rw [mul_adjugate, h.det, one_smul])
    let A : Matrix D D O := of fun i j => ⟨M i j, h.entry i j⟩
    have hh : (algebraMap O K).mapMatrix A.adjugate = M.adjugate :=
      RingHom.map_adjugate _ A
    rw [he, ← hh]
    exact (A.adjugate i j).property
  det := by
    have he := congrArg Matrix.det (nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp h.unit))
    rwa [det_mul, h.det, mul_one, det_one] at he

end Unimodular

namespace Valued

omit [DecidableEq D] [Fintype D] in
def column (O : ValuationSubring K) (j : D) : Matrix D D K →ₗ[O] (D → K) where
  toFun M := M.col j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (U : Subalgebra O (Matrix D D K))

def lattice : Submodule O (D → K) := ⨆ j, U.toSubmodule.map (column O j)

theorem finite (hf : U.toSubmodule.FG) : (lattice U).FG :=
  Submodule.fg_iSup _ fun _ => hf.map _

theorem col_mem (h : M ∈ U) (j : D) : M.col j ∈ lattice U :=
  Submodule.mem_iSup_of_mem j ⟨M, h, rfl⟩

theorem standard (j : D) : Pi.single j 1 ∈ lattice U := by
  have hh := col_mem U U.one_mem j
  rwa [← mulVec_single_one, one_mulVec] at hh

theorem stable (h : M ∈ U) {x : D → K} (hx : x ∈ lattice U) : M *ᵥ x ∈ lattice U := by
  suffices hh : lattice U ≤ (lattice U).comap (M.mulVecLin.restrictScalars O) from hh hx
  apply iSup_le
  rintro j x ⟨N, hn, rfl⟩
  exact col_mem U (U.mul_mem h hn) j

theorem frame (hf : U.toSubmodule.FG) :
    ∃ B : Matrix D D K, IsUnit B ∧
      ∀ M ∈ U, M.det = 1 → Unimodular O (B⁻¹ * M * B) := by
  obtain ⟨B, hu, hb⟩ := basis (finite U hf) (standard U)
  refine ⟨B, hu, fun M hm hd => ⟨?_, ?_⟩⟩
  · intro i j
    have hj : B.col j ∈ lattice U := by rw [← hb]; exact subset_span ⟨j, rfl⟩
    rw [Matrix.mul_assoc]
    exact coordinates hu hb (stable U hm hj) i
  · have hh := congrArg Matrix.det (nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hu))
    rw [det_mul, det_one] at hh
    rw [det_mul, det_mul, hd, mul_one, hh]

end Valued

namespace Returns
variable [Nonempty D] {r : Returns D K} {n : ℕ}

theorem integral_frame (hn : 0 < n) (hm : r.atLength n M) (hi : IsIntegral O M) :
    ∃ B : Matrix D D K, IsUnit B ∧
      ∀ {l P}, r.atLength l P → Unimodular O (B⁻¹ * P * B) := by
  obtain ⟨B, hb, he⟩ := Valued.frame (r.actions O) (finite O hn hm hi)
  exact ⟨B, hb, fun h => he _ (mem_actions O h) (r.det h)⟩

end Returns
end
end Holant.Residual
