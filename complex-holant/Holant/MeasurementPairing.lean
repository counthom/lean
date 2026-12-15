import Holant.MeasurementRays

/-!
# The nondegenerate bicharacter on rays

The scalar is recovered from the commutator of any representatives. A trivial
pairing against all letters means the representative commutes with the full
matrix algebra. The trace condition makes the identity the only such ray.
-/

namespace Holant.Measurement.RaySystem
open Matrix
noncomputable section

variable {G D : Type*} [CommGroup G] [Fintype G] [Fintype D] [DecidableEq D]
  (P : RaySystem G D)

def omega (x y : G) : ℂˣ := P.factor x y * (P.factor y x)⁻¹

theorem swap (x y : G) : P.omega y x = (P.omega x y)⁻¹ := by
  rw [omega, omega, _root_.mul_inv_rev, inv_inv]

theorem twist (x y : G) :
    P.U x * P.U y = scale D (P.omega x y) * (P.U y * P.U x) := by
  rw [P.mul x y, P.mul y x, omega, map_mul, map_inv, mul_assoc,
    inv_mul_cancel_left, mul_comm x y]

theorem commutator (x y : G) :
    P.U x * P.U y * (P.U x)⁻¹ * (P.U y)⁻¹ = scale D (P.omega x y) := by
  rw [P.twist, mul_assoc _ (P.U y * P.U x), mul_inv_cancel_right, mul_inv_cancel_right]

variable [Nonempty D]

theorem omega_mul_left (x y z : G) : P.omega (x * y) z = P.omega x z * P.omega y z := by
  have he : P.U x * P.U y * P.U z =
      scale D (P.omega x z * P.omega y z) * (P.U z * (P.U x * P.U y)) := by
    rw [mul_assoc, P.twist y z, (scale_commutes _ (P.U x)).symm.left_comm,
      ← mul_assoc (P.U x) (P.U z), P.twist x z, mul_comm (P.omega x z), map_mul]
    simp only [mul_assoc]
  rw [P.mul x y, mul_assoc, P.twist (x * y) z,
    (scale_commutes _ (P.U z)).symm.left_comm,
    (scale_commutes (P.factor x y) (scale D (P.omega x z * P.omega y z))).symm.left_comm] at he
  exact scale_injective (mul_right_cancel (mul_left_cancel he))

theorem omega_mul_right (x y z : G) : P.omega x (y * z) = P.omega x y * P.omega x z := by
  rw [P.swap (y * z) x, P.omega_mul_left, _root_.mul_inv_rev, ← P.swap z x, ← P.swap y x, mul_comm]

theorem omega_one_left (y : G) : P.omega 1 y = 1 := by
  have h := P.omega_mul_left 1 1 y
  rw [one_mul] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

theorem omega_one_right (x : G) : P.omega x 1 = 1 := by
  rw [P.swap 1 x, P.omega_one_left, inv_one]

def character (x : G) : G →* ℂˣ where
  toFun := P.omega x
  map_one' := P.omega_one_right x
  map_mul' := P.omega_mul_right x

theorem root {N : ℕ} (hn : Fintype.card G ∣ N) (x y : G) : P.omega x y ^ N = 1 := by
  obtain ⟨k, rfl⟩ := hn
  change P.character x y ^ _ = _
  rw [pow_mul, ← map_pow, pow_card_eq_one, map_one, one_pow]

theorem kernel_left {x : G} (h : ∀ y, P.omega x y = 1) : x = 1 := by
  let A := (P.U x).val
  have hall (B : Matrix D D ℂ) : A * B = B * A := by
    have hb : B ∈ Submodule.span ℂ (Set.range fun g => (P.U g).val) :=
      P.spans.symm ▸ Submodule.mem_top
    induction hb using Submodule.span_induction with
    | mem _ he =>
      obtain ⟨y, rfl⟩ := he
      have hh := P.twist x y
      rw [h, map_one, one_mul] at hh
      exact congrArg Units.val hh
    | zero => rw [Matrix.mul_zero, Matrix.zero_mul]
    | add M N _ _ hm hn => rw [Matrix.mul_add, Matrix.add_mul, hm, hn]
    | smul c M _ hm => rw [Matrix.mul_smul, Matrix.smul_mul, hm]
  obtain ⟨c, hc⟩ := scalar_of_commute_all hall
  by_contra hx
  have ht : A.trace = 0 := P.trace_zero x hx
  rw [hc, trace_smul, trace_one, smul_eq_mul] at ht
  have hz : c = 0 := (mul_eq_zero.mp ht).resolve_right (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  exact (P.U x).isUnit.ne_zero (hc.trans (by rw [hz, zero_smul]))

theorem kernel_right {x : G} (h : ∀ y, P.omega y x = 1) : x = 1 := by
  apply P.kernel_left
  intro y
  rw [P.swap y x, h, inv_one]

end
end Holant.Measurement.RaySystem
