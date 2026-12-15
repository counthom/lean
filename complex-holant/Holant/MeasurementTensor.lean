import Holant.MeasurementPairing

/-!
# Equally oriented tensor powers

A finite tuple of square matrices acts on the function space of tuples of
coordinates. Scalar ambiguities cancel on integer rows whose sum is zero.
The quadratic and bilinear phase laws then give honest multiplication and
commutation.
-/

namespace Holant.Measurement
open Matrix
noncomputable section

variable {I D : Type*} [Fintype I]

def tensor (A : I → Matrix D D ℂ) : Matrix (I → D) (I → D) ℂ :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)

theorem tensor_smul (c : I → ℂ) (A : I → Matrix D D ℂ) :
    tensor (fun i => c i • A i) = (∏ i, c i) • tensor A := by
  ext x y
  simp only [tensor, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

variable [DecidableEq I] [Fintype D]

theorem tensor_mul (A B : I → Matrix D D ℂ) :
    tensor A * tensor B = tensor (fun i => A i * B i) := by
  ext x y
  simp only [Matrix.mul_apply, tensor, Matrix.of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i z => A i (x i) z * B i z (y i))).symm

theorem tensor_trace (A : I → Matrix D D ℂ) :
    (tensor A).trace = ∏ i, (A i).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, tensor, Matrix.of_apply]
  exact (Fintype.prod_sum (fun i z => A i z z)).symm

variable [DecidableEq D]

omit [DecidableEq I] [Fintype D] in
theorem tensor_one : tensor (fun _ : I => (1 : Matrix D D ℂ)) = 1 := by
  ext x y
  change (∏ i, (1 : Matrix D D ℂ) (x i) (y i)) = _
  by_cases h : x = y
  · subst y
    simp
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := Function.ne_iff.mp h
    rw [Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

omit [DecidableEq I] in
theorem prod_phase (c : ℂˣ) (e : I → ℤ) :
    ∏ i, ((c ^ e i : ℂˣ) : ℂ) = ((c ^ (∑ i, e i) : ℂˣ) : ℂ) := by
  suffices h : ∀ s : Finset I, ∏ i ∈ s, ((c ^ e i : ℂˣ) : ℂ) =
      ((c ^ (∑ i ∈ s, e i) : ℂˣ) : ℂ) from h Finset.univ
  intro s
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add, Units.val_mul]

omit [DecidableEq I] in
theorem tensor_cancel_phase {A B : I → RayMatrix D} {e : I → ℤ} {c : ℂˣ}
    (h : ∀ i, A i = scale D (c ^ e i) * B i) (hc : c ^ (∑ i, e i) = 1) :
    tensor (fun i => (A i).val) = tensor (fun i => (B i).val) := by
  simp only [h, scale_val_mul]
  rw [tensor_smul, prod_phase, hc, Units.val_one, one_smul]

def powered (v : I → ℤ) (A : RayMatrix D) : Matrix (I → D) (I → D) ℂ :=
  tensor (fun i => (A ^ v i).val)

omit [DecidableEq I] in
theorem powered_one (v : I → ℤ) : powered v (1 : RayMatrix D) = 1 := by
  simp only [powered, one_zpow, Units.val_one, tensor_one]

omit [DecidableEq I] in
theorem powered_scale {v : I → ℤ} (h : ∑ i, v i = 0) (c : ℂˣ) (A : RayMatrix D) :
    powered v (scale D c * A) = powered v A := by
  apply tensor_cancel_phase (e := v) (c := c)
  · intro i
    rw [(scale_commutes c A).mul_zpow, map_zpow]
  · rw [h, zpow_zero]

theorem powered_twist_mul {A B : RayMatrix D} {c : ℂˣ} {v : I → ℤ}
    (h : A * B = scale D c * (B * A)) (hc : c ^ (∑ i, pairs (v i)) = 1) :
    powered v A * powered v B = powered v (A * B) := by
  unfold powered
  rw [tensor_mul]
  simp only [← Units.val_mul]
  apply tensor_cancel_phase (e := fun i => pairs (v i)) (c := c) _ hc
  intro i
  rw [twist_product h (scale_commutes _ _) (scale_commutes _ _), map_zpow]

theorem powered_commute {A B : RayMatrix D} {c : ℂˣ} {v w : I → ℤ}
    (h : A * B = scale D c * (B * A)) (hc : c ^ (v ⬝ᵥ w) = 1) :
    Commute (powered v A) (powered w B) := by
  rw [commute_iff_eq, powered, powered, tensor_mul, tensor_mul]
  simp only [← Units.val_mul]
  apply tensor_cancel_phase (e := fun i => v i * w i) (c := c) _ hc
  intro i
  rw [twist_zpow h (scale_commutes _ _) (scale_commutes _ _), map_zpow]

theorem phase_of_dvd {N : ℕ} {e : ℤ} {c : ℂˣ} (hc : c ^ N = 1) (he : (N : ℤ) ∣ e) :
    c ^ e = 1 := by
  obtain ⟨k, rfl⟩ := he
  rw [zpow_mul, zpow_natCast, hc, one_zpow]

end
end Holant.Measurement
