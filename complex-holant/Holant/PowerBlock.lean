import Holant.PowerRestriction

/-! # The grouped subspace is a union of measurement lines -/

open Matrix
noncomputable section
namespace Holant.Measurement.Device
open Classical Tower Layout Layout.Network.Refinement
variable {Γ : Menu} {k : Subfield ℂ} {W J : Type} [Fintype W] [DecidableEq W]
  [Fintype J] [DecidableEq J] [Nonempty J] {w : Bundle W} {v : J → J ⊕ J → ℤ}
  (d : Device k Γ w v)

theorem compress_lines (i : Σ u, J → d.G u) :
    d.supportCarrier.R * d.S.aligned d.P d.e v i * d.supportCarrier.E =
      d.supportCarrier.Q i := d.supportCarrier.compressed i

theorem inside (b : d.B) (i : Σ u, J → d.G u) :
    ∃ z : ℂ, d.supportCarrier.R * d.powerSpace.into b 1 * d.supportCarrier.E *
      d.supportCarrier.Q i = z • d.supportCarrier.Q i ∧ d.supportCarrier.Q i *
        (d.supportCarrier.R * d.powerSpace.into b 1 * d.supportCarrier.E) =
          z • d.supportCarrier.Q i := by
  obtain ⟨z,l,r⟩ := d.block_commute b i
  have a := congrArg (fun M => d.supportCarrier.R * M * d.supportCarrier.E) l
  have e := congrArg (fun M => d.supportCarrier.R * M * d.supportCarrier.E) r
  simp only [Matrix.mul_smul,Matrix.smul_mul,d.compress_lines] at a e
  rw [← d.supportCarrier.recover i] at a e
  refine ⟨z,?_,?_⟩
  · simp only [← Matrix.mul_assoc] at a
    rw [Matrix.mul_assoc,d.supportCarrier.retract,Matrix.mul_one] at a
    exact a
  simp only [Matrix.mul_assoc] at e ⊢
  rw [← Matrix.mul_assoc,d.supportCarrier.retract,Matrix.one_mul] at e
  exact e

abbrev lines : Edge := ⟨d.supportCarrier.q,d.supportCarrier.sectors⟩

def powerBlock (b : d.B) : Block d.lines (J ⊕ J → d.D b) where
  put := d.supportCarrier.R * d.powerSpace.put b
  read := d.powerSpace.read b * d.supportCarrier.E
  retract := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc (d.powerSpace.read b),d.retain_read,d.powerSpace.same]
  stable i := by
    have e : d.supportCarrier.R * d.powerSpace.put b *
        (d.powerSpace.read b * d.supportCarrier.E) =
        d.supportCarrier.R * d.powerSpace.into b 1 * d.supportCarrier.E := by
      simp only [Corners.into,Matrix.mul_one,Matrix.mul_assoc]
    rw [e]
    exact d.inside b i

theorem power_at (b : d.B) (s : Bool) :
    (d.powerBlock b).take s *
      (if s then d.supportCarrier.R else d.supportCarrier.Eᵀ) =
    if s then d.powerSpace.read b else (d.powerSpace.put b)ᵀ := by
  cases s
  · exact (transpose_mul _ _).symm.trans (congrArg Matrix.transpose
      ((Matrix.mul_assoc _ _ _).symm.trans (d.retain_put b)))
  exact (Matrix.mul_assoc _ _ _).trans (d.retain_read b)

end Holant.Measurement.Device
