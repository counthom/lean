import Holant.CoarseReturns

/-! # The whole equal-sector product inside the carrier of a measurement -/

open Matrix
noncomputable section
namespace Holant.Measurement.Device
open Classical Tower Layout Layout.Network.Refinement
variable {Γ : Menu} {k : Subfield ℂ} {W J : Type} [Fintype W] [DecidableEq W]
  [Fintype J] [DecidableEq J] [Nonempty J] {w : Bundle W} {v : J → J ⊕ J → ℤ}
  (d : Device k Γ w v)

abbrev powerSpace := d.S.replicas (doubles d.e)

theorem power_image :
    d.supportCarrier.E * d.supportCarrier.R = ∑ b, d.powerSpace.into b 1 :=
  d.supportCarrier.image.trans (d.powerSpace.total (G := fun b => J → d.G b)
    (P := fun b => (d.P b).measurement v) d.resolve)

theorem retain_put (b : d.B) :
    d.supportCarrier.E * d.supportCarrier.R * d.powerSpace.put b = d.powerSpace.put b := by
  rw [d.power_image,Matrix.sum_mul,Fintype.sum_eq_single b]
  · rw [Corners.into,Matrix.mul_one,Matrix.mul_assoc,d.powerSpace.same,Matrix.mul_one]
  intro j h
  rw [Corners.into,Matrix.mul_assoc,d.powerSpace.other _ _ h,Matrix.mul_zero]

theorem retain_read (b : d.B) :
    d.powerSpace.read b * (d.supportCarrier.E * d.supportCarrier.R) = d.powerSpace.read b := by
  rw [d.power_image,Matrix.mul_sum,Fintype.sum_eq_single b]
  · rw [Corners.into,Matrix.mul_one,← Matrix.mul_assoc,d.powerSpace.same,Matrix.one_mul]
  intro j h
  rw [Corners.into,Matrix.mul_one,← Matrix.mul_assoc,
    d.powerSpace.other _ _ h.symm,Matrix.zero_mul]

theorem block_commute (b : d.B) (i : Σ u, J → d.G u) :
    ∃ z : ℂ, d.powerSpace.into b 1 * d.S.aligned d.P d.e v i =
        z • d.S.aligned d.P d.e v i ∧
      d.S.aligned d.P d.e v i * d.powerSpace.into b 1 = z • d.S.aligned d.P d.e v i := by
  obtain ⟨u,i⟩ := i
  change ∃ z : ℂ, d.powerSpace.into b 1 * d.powerSpace.into u ((d.P u).measurement v i) =
    z • d.powerSpace.into u ((d.P u).measurement v i) ∧
    d.powerSpace.into u ((d.P u).measurement v i) * d.powerSpace.into b 1 =
    z • d.powerSpace.into u ((d.P u).measurement v i)
  by_cases e : b = u
  · subst u
    exact ⟨1,by simp only [Corners.into_mul,Matrix.one_mul,Matrix.mul_one,one_smul,and_self]⟩
  exact ⟨0,by rw [d.powerSpace.into_other e,d.powerSpace.into_other (Ne.symm e),zero_smul]; exact ⟨rfl,rfl⟩⟩

end Holant.Measurement.Device
