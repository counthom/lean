import Holant.MeasurementProjection

/-!
# Uniformly oriented measurements from finite systems of matrix rays

One integer code works for the whole finite list. Every copy has the same
orientation. The matrix formula is independent of the chosen representatives
and gives complementary rank-one idempotents. This is the matrix part of
Theorem 12.1 after the group and trace conditions have been established.
-/

namespace Holant.Measurement
open Matrix
noncomputable section

namespace RaySystem
variable {J G D : Type*} [CommGroup G] [Fintype G] [Fintype D] [DecidableEq D]
  [Nonempty D] (P : RaySystem G D)

theorem omega_as_trace (x y : G) : (P.omega x y : ℂ) =
    (P.U x * P.U y * (P.U x)⁻¹ * (P.U y)⁻¹).val.trace / Fintype.card D := by
  have hd : (Fintype.card D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [P.commutator, scale_val, trace_smul, trace_one, smul_eq_mul, mul_div_cancel_right₀ _ hd]

theorem omega_congr {Q : RaySystem G D}
    (h : ∀ x, ∃ z, P.U x = scale D z * Q.U x) (x y : G) :
    P.omega x y = Q.omega x y := by
  obtain ⟨c, hx⟩ := h x
  obtain ⟨d, hy⟩ := h y
  have he := P.twist x y
  rw [hx, hy, (scale_commutes d (Q.U x)).symm.mul_mul_mul_comm,
    (scale_commutes c (Q.U y)).symm.mul_mul_mul_comm, Q.twist,
    (scale_commutes c (scale D d)).eq,
    ← map_mul (scale D) d c,
    (scale_commutes (P.omega x y) _).left_comm] at he
  exact scale_injective (mul_right_cancel (mul_left_cancel he.symm))

variable [Fintype J] [DecidableEq J] {N : ℕ} {v : J → J ⊕ J → ℤ}

/-- The explicit measurement on copies indexed by two copies of the row set. -/
def measurement (v : J → J ⊕ J → ℤ) (s : J → G) :
    Matrix (J ⊕ J → D) (J ⊕ J → D) ℂ :=
  (Fintype.card (J → G) : ℂ)⁻¹ •
    ∑ t : J → G, ((∏ i, P.omega (s i) (t i) : ℂˣ) : ℂ) • P.action v t

theorem measurement_resolution (hn : Fintype.card G ∣ N) (hv : IntegerRows (2 * N) v) :
    Resolution (P.measurement v) :=
  (P.tuplePairing J).resolution (P.representation hn hv)
    (P.action_trace_one v) (fun _ ht => P.action_trace_zero hv ht)

theorem measurement_congr {Q : RaySystem G D} (h : ∀ x, ∃ z, P.U x = scale D z * Q.U x)
    (hv : IntegerRows (2 * N) v) : P.measurement v = Q.measurement v := by
  have ha (t : J → G) : P.action v t = Q.action v t := by
    have he (j : J) : powered (v j) (P.U (t j)) = powered (v j) (Q.U (t j)) := by
      obtain ⟨c, hc⟩ := h (t j)
      rw [hc, powered_scale (hv.total j)]
    simp only [action, he]
  funext s
  simp only [measurement, ha, P.omega_congr h]

end RaySystem

/-- 16N oriented copies for a common multiple N of the group orders. -/
theorem copy_count (N : ℕ) :
    Fintype.card (Index (2 * N) ⊕ Index (2 * N)) = 16 * N := by
  simp only [Index, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- The order, the code and the number of copies are shared by all sectors,
including sectors with different matrix dimensions and different groups. -/
theorem uniform_measurement {B : Type*} [Fintype B] {G D : B → Type*}
    [∀ b, CommGroup (G b)] [∀ b, Fintype (G b)]
    [∀ b, Fintype (D b)] [∀ b, DecidableEq (D b)] [∀ b, Nonempty (D b)]
    (P : ∀ b, RaySystem (G b) (D b)) :
    ∃ (N : ℕ) (v : Index (2 * N) → Index (2 * N) ⊕ Index (2 * N) → ℤ),
      0 < N ∧ IntegerRows (2 * N) v ∧
      ∀ b, Fintype.card (G b) ∣ N ∧ Resolution ((P b).measurement v) := by
  let N := ∏ b, Fintype.card (G b)
  have hn : 0 < N := Finset.prod_pos fun _ _ => Fintype.card_pos
  obtain ⟨v, hv⟩ := exists_integer_rows (show 0 < 2 * N by omega)
  refine ⟨N, v, hn, hv, fun b => ?_⟩
  have hd : Fintype.card (G b) ∣ N :=
    Finset.dvd_prod_of_mem (fun i => Fintype.card (G i)) (Finset.mem_univ b)
  exact ⟨hd, (P b).measurement_resolution hd hv⟩

end
end Holant.Measurement
