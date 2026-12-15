import Holant.MeasurementBlockLetters
import Holant.Central

/-!
# Central projections in the matrix-space algebra

Closure under the proof adjoint makes every central idempotent orthogonal.
The central scalar-line projection is one of the primitive idempotents.
These statements concern proof coordinates only.
-/

namespace Holant
open Matrix
open scoped ComplexOrder
noncomputable section

namespace Measurement

variable {A : Type} [Fintype A] [DecidableEq A]

omit [DecidableEq A] in
theorem orthogonal_of_commute {M : Sq A} (h : M * M = M) (hc : M * Mᴴ = Mᴴ * M) :
    OrthProj M := by
  have ha : Mᴴ * Mᴴ = Mᴴ := by rw [← conjTranspose_mul, h]
  have hb : Mᴴ * (M - M * Mᴴ) = 0 := by
    rw [Matrix.mul_sub, hc, ← Matrix.mul_assoc, ha, sub_self]
  have he : M = M * Mᴴ := by
    apply sub_eq_zero.mp
    apply conjTranspose_mul_self_eq_zero.mp
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.sub_mul,
      hb, Matrix.mul_assoc, hb, Matrix.mul_zero, sub_zero]
  exact ⟨he.symm ▸ isHermitian_mul_conjTranspose_self M, h⟩

theorem scalarLine_sandwich (Z : Super A A) :
    scalarLine A * Z * scalarLine A =
      ((act Z 1).trace / Fintype.card A) • scalarLine A := by
  apply super_ext
  intro X
  rw [act_mul, act_mul, scalarLine_action X, act_smul, act_smul, scalarLine_action,
    act_scaled, scalarLine_action, smul_comm]

variable [Nonempty A]

theorem scalarLine_one : act (scalarLine A) 1 = 1 := by
  rw [scalarLine_action, Matrix.trace_one, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
    one_smul]

theorem scalarLine_ne : scalarLine A ≠ 0 := by
  intro hz
  have hh := scalarLine_one (A := A)
  rw [hz] at hh
  simp only [act, zero_mulVec] at hh
  exact zero_ne_one (show (0 : Sq A) = 1 from hh)

theorem scalarLine_idem : scalarLine A * scalarLine A = scalarLine A := by
  apply super_ext
  intro X
  rw [act_mul, scalarLine_action X, act_smul, scalarLine_one]

end Measurement

namespace MatrixSystem
open Measurement Classical

variable {A : Type} [Fintype A] [DecidableEq A] {S : Subalgebra ℂ (Sq A)}
  (d : MatrixSystem S)

theorem central_commute (x : d.X) {M : Sq A} (h : M ∈ S) :
    d.central x * M = M * d.central x := by
  let L := d.alg ⟨M, h⟩
  have he : d.into L = M := by
    change (d.alg.symm (d.alg _)).val = _
    rw [d.alg.symm_apply_apply]
  rw [← he, central, ← map_mul, ← map_mul]
  congr 1
  funext y
  by_cases hy : y = x
  · subst y
    simp
  · simp [Pi.single_eq_of_ne hy]

theorem central_orthogonal (ha : ∀ M ∈ S, Mᴴ ∈ S) (x : d.X) :
    OrthProj (d.central x) := by
  apply orthogonal_of_commute _ (d.central_commute x (ha _ (d.central_mem x)))
  rw [d.central_mul, ite_eq_left rfl]

theorem below_central {P : Sq A} (h : P ∈ S) (hp : P * P = P) (hn : P ≠ 0)
    (hc : ∀ X ∈ S, P * X = X * P) :
    ∃ x, d.central x * P = d.central x := by
  let L := d.alg ⟨P, h⟩
  have he : d.into L = P := by
    change (d.alg.symm (d.alg _)).val = _
    rw [d.alg.symm_apply_apply]
  have hm : L * L = L := d.inj (by rw [map_mul, he, hp])
  have hz : L ≠ 0 := fun h₀ => hn (by rw [← he, h₀, map_zero])
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hz
  change L x ≠ 0 at hx
  have hcomm (X : Sq (d.D x)) : L x * X = X * L x := by
    let V : ∀ y, Sq (d.D y) := Pi.single x X
    have hh : L * V = V * L := by
      apply d.inj
      rw [map_mul, map_mul, he]
      exact hc _ (d.alg.symm V).property
    simpa [V] using congrFun hh x
  obtain ⟨c, heq⟩ := scalar_of_commute_all hcomm
  have h1 : c = 1 := by
    apply smul_left_injective ℂ hx
    change c • L x = (1 : ℂ) • L x
    rw [one_smul, ← Matrix.one_mul (L x), ← Matrix.smul_mul, ← heq, Matrix.one_mul]
    exact congrFun hm x
  rw [h1, one_smul] at heq
  refine ⟨x, ?_⟩
  rw [← he, central, ← map_mul]
  congr 1
  funext y
  by_cases hy : y = x
  · subst y
    simp [heq]
  · simp [Pi.single_eq_of_ne hy]

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]
  {C : Subalgebra ℂ (Super T T)} (m : MatrixSystem C)

theorem scalarLine_mem (h : scalarLine T ∈ C)
    (hc : ∀ X ∈ C, scalarLine T * X = X * scalarLine T) :
    scalarLine T ∈ Set.range m.central := by
  obtain ⟨x, hx⟩ := m.below_central h scalarLine_idem scalarLine_ne hc
  have hz := hc _ (m.central_mem x)
  rw [hx] at hz
  have he := scalarLine_sandwich (m.central x)
  rw [hz, hx] at he
  let c := (act (m.central x) 1).trace / Fintype.card T
  have h1 : c = 1 := by
    apply smul_left_injective ℂ (m.central_ne x)
    change c • m.central x = (1 : ℂ) • m.central x
    calc
      _ = (c • scalarLine T) * m.central x := by rw [Matrix.smul_mul, hz]
      _ = _ := by rw [← he, m.central_mul, ite_eq_left rfl, one_smul]
  change m.central x = c • scalarLine T at he
  exact ⟨x, by rw [he, h1, one_smul]⟩

end MatrixSystem
end
end Holant
