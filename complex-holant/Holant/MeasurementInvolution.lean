import Holant.MeasurementInput

/-!
# Positivity for the original physical trace

The induced dagger is an involutive conjugate-linear algebra
anti-automorphism. The trace form weighs each Hilbert–Schmidt product
by the actual positive multiplicity of the corresponding block.
-/

namespace Holant.MatrixSystem
open Matrix Classical
open scoped MatrixOrder ComplexOrder
noncomputable section

variable {W : Type} [Fintype W] [DecidableEq W] {S : Subalgebra ℂ (Sq W)} (d : MatrixSystem S)

def dagger (X : S) : S := ⟨d.sharp X, d.sharp_mem X⟩

theorem dagger_apply (X : S) (b : d.X) : d.alg (d.dagger X) b = (d.alg X b)ᴴ :=
  d.sharp_apply _ _

theorem dagger_involutive : Function.Involutive d.dagger := by
  intro X
  apply d.alg.injective
  funext b
  rw [d.dagger_apply, d.dagger_apply, conjTranspose_conjTranspose]

theorem dagger_one : d.dagger 1 = 1 := by
  apply d.alg.injective
  funext b
  rw [d.dagger_apply, map_one, Pi.one_apply, conjTranspose_one]

theorem dagger_mul (X Y : S) : d.dagger (X * Y) = d.dagger Y * d.dagger X := by
  apply d.alg.injective
  funext b
  rw [d.dagger_apply, map_mul, map_mul, Pi.mul_apply, Pi.mul_apply, d.dagger_apply,
    d.dagger_apply, conjTranspose_mul]

theorem dagger_add (X Y : S) : d.dagger (X + Y) = d.dagger X + d.dagger Y := by
  apply d.alg.injective
  funext b
  rw [d.dagger_apply, map_add, map_add, Pi.add_apply, Pi.add_apply, d.dagger_apply,
    d.dagger_apply, conjTranspose_add]

theorem dagger_smul (c : ℂ) (X : S) : d.dagger (c • X) = star c • d.dagger X := by
  apply d.alg.injective
  funext b
  rw [d.dagger_apply, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, d.dagger_apply,
    conjTranspose_smul]

theorem physical_trace (X : S) :
    X.val.trace = ∑ b, (Fintype.card (d.parts.W b) : ℂ) * (d.alg X b).trace := by
  let : ∀ b, Nonempty (d.parts.W b) := d.parts.neW
  have he : X.val = ∑ b, d.central b * X.val := by rw [← Matrix.sum_mul, d.total, Matrix.one_mul]
  conv_lhs => rw [he, trace_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [d.restrict_letter b X.property, (d.sectorFrames.first b).trace]
  simp [Measurement.Corners.first, Measurement.Corners.embedding,
    Measurement.TraceEmbedding.after, Measurement.TraceEmbedding.coordinates,
    Measurement.TraceEmbedding.spectator]

theorem dagger_trace (X : S) : (d.dagger X).val.trace = star X.val.trace := by
  simp only [d.physical_trace, d.dagger_apply, trace_conjTranspose, star_sum, star_mul,
    star_natCast]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem dagger_pairing (X Y : S) :
    (d.sharp X * Y.val).trace =
      ∑ b, (Fintype.card (d.parts.W b) : ℂ) * ((d.alg X b)ᴴ * d.alg Y b).trace := by
  change (d.dagger X * Y).val.trace = _
  rw [d.physical_trace, map_mul]
  simp only [Pi.mul_apply, d.dagger_apply]

theorem dagger_hermitian (X Y : S) :
    (d.sharp X * Y.val).trace = star (d.sharp Y * X.val).trace := by
  change (d.dagger X * Y).val.trace = star (d.dagger Y * X).val.trace
  rw [← d.dagger_trace, d.dagger_mul, d.dagger_involutive]

theorem dagger_positive {X : S} (hx : X ≠ 0) : 0 < (d.sharp X * X.val).trace := by
  rw [d.dagger_pairing]
  have hn : d.alg X ≠ 0 := by
    intro he
    exact hx (d.alg.injective (he.trans (map_zero _).symm))
  obtain ⟨b, hb⟩ := Function.ne_iff.mp hn
  change d.alg X b ≠ 0 at hb
  apply Finset.sum_pos'
  · exact fun i _ => mul_nonneg (Nat.cast_nonneg _) (posSemidef_conjTranspose_mul_self _).trace_nonneg
  let : Nonempty (d.parts.W b) := d.parts.neW b
  refine ⟨b, Finset.mem_univ _, mul_pos (Nat.cast_pos.mpr Fintype.card_pos) ?_⟩
  exact lt_of_le_of_ne (posSemidef_conjTranspose_mul_self _).trace_nonneg
    (fun h => hb (trace_conjTranspose_mul_self_eq_zero_iff.mp h.symm))

end
end Holant.MatrixSystem
