import Holant.MeasurementDisplay

/-!
# Supported inverses through trace embeddings

Adding the complementary identity is only an algebraic device. It is
multiplicative and carries units to units. No complement has to be drawn
when the active projection depends on a classical label.
-/

namespace Holant.Measurement.TraceEmbedding
open Matrix
noncomputable section

variable {W D I : Type} [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]
  (E : TraceEmbedding D W)

theorem complete_mul (X Y : Sq D) :
    (1 - E.repr 1 + E.repr X) * E.repr Y = E.repr (X * Y) := by
  rw [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, ← E.mul, Matrix.one_mul, sub_self,
    zero_add, E.mul]

def complete : Sq D →* Sq W where
  toFun X := 1 - E.repr 1 + E.repr X
  map_one' := sub_add_cancel _ _
  map_mul' X Y := by
    rw [Matrix.mul_add, Matrix.mul_sub, E.complete_mul, E.complete_mul,
      Matrix.mul_one, Matrix.mul_one]
    abel

theorem complete_inv (X : Sq D) (h : IsUnit X) :
    (E.complete X)⁻¹ = E.complete X⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [← map_mul, Matrix.mul_nonsing_inv X (Matrix.isUnit_iff_isUnit_det X |>.mp h), map_one]

theorem complete_corner (P M : Sq D) :
    E.complete (1 - P + M) = 1 - E.repr P + E.repr M := by
  change 1 - E.repr 1 + E.repr (1 - P + M) = _
  rw [map_add, map_sub]
  abel

theorem gram_unit [Fintype I] {P : Sq D} {M : I → Sq D} (h : Corner P M) :
    IsUnit (1 - E.repr P + ∑ i, E.repr ((M i)ᴴ * M i)) := by
  have he := h.gram_unit.map E.complete
  rw [gramSum, E.complete_corner, map_sum] at he
  exact he

theorem gram_normalized [Fintype I] {P : Sq D} {M : I → Sq D} (h : Corner P M) (i : I) :
    (1 - E.repr P + ∑ j, E.repr ((M j)ᴴ * M j))⁻¹ * E.repr P * E.repr ((M i)ᴴ * M i) =
      E.repr (normalizedProducts P M i) := by
  rw [Matrix.mul_assoc, ← E.mul, h.product_left, ← map_sum, ← E.complete_corner]
  change (E.complete (gramSum P M))⁻¹ * E.repr ((M i)ᴴ * M i) = _
  rw [E.complete_inv _ h.gram_unit]
  exact E.complete_mul _ _

end
end Holant.Measurement.TraceEmbedding
