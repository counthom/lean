import Holant.RetainedSupport

/-! # The whole prescribed sector of the opposite carrier -/

open Matrix
noncomputable section
namespace Holant.Measurement.Device
open Classical Tower Reversed
variable {Γ : Menu} {k : Subfield ℂ} {W J : Type} [Fintype W] [DecidableEq W]
  [Fintype J] [DecidableEq J] [Nonempty J] {w : Bundle W} {v : J → J ⊕ J → ℤ}
  (d : Device k Γ w v) (b : d.B)

abbrev selectPair := d.S.matrixSpace.into b 1

theorem pair_wire (hg : Γ.over k) : Has k Γ (ends w) (d.selectPair b) := by
  have hp : Exposed k Γ (label d.B d.id) w (fun b => d.S.into b 1) :=
    d.labels.controlDraw true
  have e : Exposed k Γ (label d.B d.id) (ends w) (fun i => d.selectPair i) := by
    simp_rw [selectPair,d.S.matrixSpace_sector]
    exact hp.tensor hp.dual_gate (Copies.atom d.labels)
  exact e.pin (d.labels.alphabet.copies hg) b

theorem pair_held :
    d.selectPair b * d.orientedCarrier.E * d.orientedCarrier.R * d.selectPair b =
    d.selectPair b := by
  rw [Matrix.mul_assoc _ _ d.orientedCarrier.R,d.orientedCarrier.image,d.S.mixed_sum,
    Matrix.mul_sum,Finset.sum_eq_single b]
  · rw [selectPair,d.S.matrixSpace.into_mul,Matrix.one_mul,
      d.S.matrixSpace.into_mul,Matrix.one_mul]
  · exact fun a _ h => d.S.matrixSpace.into_other (Ne.symm h) _ _
  · simp

theorem pair_gate (x y : d.G b) :
    (d.selectPair b * d.orientedCarrier.E * d.orientedCarrier.c.E ⟨b,x⟩) *
      (d.orientedCarrier.c.R ⟨b,y⟩ * (d.orientedCarrier.R * d.selectPair b)) =
    d.S.matrixSpace.into b (Shift.endsGate (d.P b) x y) := by
  rw [Matrix.mul_assoc (d.selectPair b),← Matrix.mul_assoc (d.orientedCarrier.c.R _),
    Matrix.mul_assoc (d.selectPair b),← Matrix.mul_assoc (d.orientedCarrier.E * _),
    d.oriented,selectPair,d.S.matrixSpace.into_mul,Matrix.mul_one,
    d.S.matrixSpace.into_mul,Matrix.one_mul]

theorem pair_sum :
    ∑ j : d.G b, d.S.mixed d.P ⟨b,j⟩ = d.selectPair b := by
  simp_rw [d.S.mixed_eq]
  rw [← d.S.matrixSpace.into_sum,((d.P b).mixed_resolution).complete]

end Holant.Measurement.Device
