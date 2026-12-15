import Holant.TwistProduct

/-! # The commutator pairing under products and relabelling -/

open Matrix
noncomputable section
namespace Holant.Measurement.RaySystem
open Classical Residual
variable {E : Type} [Fintype E] [DecidableEq E] {G D : E → Type}
  [∀ i, CommGroup (G i)] [∀ i, Fintype (G i)] [∀ i, Fintype (D i)]
  [∀ i, DecidableEq (D i)] (P : ∀ i, RaySystem (G i) (D i))

theorem assembled_omega [∀ i, Nonempty (D i)] (x y : ∀ i, G i) :
    (assembled P).omega x y = ∏ i, (P i).omega (x i) (y i) := by
  apply scale_injective (D := ∀ i, D i)
  apply mul_right_cancel (b := (assembled P).U y * (assembled P).U x)
  rw [← twist]
  apply Units.ext
  rw [scale_val_mul,Units.val_mul,Units.val_mul]
  simp only [assembled,productUnit,across_mul,← Units.val_mul,
    RaySystem.twist (P _) (x _) (y _),scale_val_mul,across_scale]

section
variable {A H : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype H] [CommGroup H]
    (Q : RaySystem H A)

theorem omega_transport (T : RayMatrix A) (f r : H → H)
    (tw : ∀ g, Q.U (f g) * T = T * Q.U (r g)) (x y : H) :
    Q.omega (f x) (f y) = Q.omega (r x) (r y) := by
  have e (x y) : Q.U (f x) * Q.U (f y) * T = T * (Q.U (r x) * Q.U (r y)) := by
    rw [mul_assoc,tw,← mul_assoc,tw,mul_assoc]
  apply scale_injective (D := A)
  apply mul_right_cancel (b := T * (Q.U (r y) * Q.U (r x)))
  rw [← e y x,← mul_assoc,← Q.twist,e x y,Q.twist (r x),
    (scale_commutes _ T).symm.left_comm,e y x]

end
end Holant.Measurement.RaySystem
