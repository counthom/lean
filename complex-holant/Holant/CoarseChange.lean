import Holant.CoarseProjection

/-! # Restricting a change of basis to a union of sectors -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Refinement
open Classical Replica Residual Tower
variable {A : Edge} {T : Type} [Fintype T] [DecidableEq T]
namespace Block
variable (d : Block A T) (X Y : Blocks A.sectors.V)

def action : Sq T := d.read * Tower.assemble A.sectors.c X * d.put

theorem read_action :
    d.action X * d.read = d.read * Tower.assemble A.sectors.c X := by
  rw [action,Matrix.mul_assoc,Matrix.mul_assoc,← d.commute,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,d.retract,Matrix.one_mul]

theorem put_action :
    d.put * d.action X = Tower.assemble A.sectors.c X * d.put := by
  rw [action,← Matrix.mul_assoc,← Matrix.mul_assoc,d.commute,
    Matrix.mul_assoc,Matrix.mul_assoc,d.retract,Matrix.mul_one]

theorem inverse (h : ∀ i, Y i * X i = 1) : d.action Y * d.action X = 1 := by
  have e : Y * X = 1 := funext h
  change _ * (d.read * Tower.assemble A.sectors.c X * d.put) = _
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,d.read_action,Matrix.mul_assoc d.read,
    ← A.sectors.laws.assemble_mul,e,A.sectors.laws.assemble_one,A.sectors.total,
    Matrix.mul_one,d.retract]

theorem on_insert (i : A.sectors.I) :
    Tower.assemble A.sectors.c X * A.sectors.c.E i = A.sectors.c.E i * X i := by
  change (∑ j, insertBlock A.sectors.c j (X j)) * A.sectors.c.E i = _
  simp only [insertBlock,rect_apply]
  rw [Matrix.sum_mul,Fintype.sum_eq_single i]
  · rw [Matrix.mul_assoc,A.sectors.laws.retract,Matrix.mul_one]
  intro j h
  rw [Matrix.mul_assoc,A.sectors.laws.between h,Matrix.mul_zero]

theorem on_read (i : A.sectors.I) :
    A.sectors.c.R i * Tower.assemble A.sectors.c X = X i * A.sectors.c.R i := by
  change A.sectors.c.R i * (∑ j, insertBlock A.sectors.c j (X j)) = _
  simp only [insertBlock,rect_apply]
  rw [Matrix.mul_sum,Fintype.sum_eq_single i]
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,A.sectors.laws.retract,Matrix.one_mul]
  intro j h
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,A.sectors.laws.between h.symm,
    Matrix.zero_mul,Matrix.zero_mul]

def take (b : Bool) : Matrix T A.port.ι ℂ := if b then d.read else d.putᵀ

theorem positive (i : A.sectors.I) :
    d.action X * (d.take true * A.sectors.source i true) =
      d.take true * A.sectors.source i true * X i := by
  change _ * (d.read * A.sectors.c.E i) = d.read * A.sectors.c.E i * _
  rw [← Matrix.mul_assoc,d.read_action,Matrix.mul_assoc,on_insert,Matrix.mul_assoc]

theorem negative (i : A.sectors.I) :
    (d.action X)ᵀ * (d.take false * A.sectors.source i false) =
      d.take false * A.sectors.source i false * (X i)ᵀ := by
  change _ * (d.putᵀ * (A.sectors.c.R i)ᵀ) = d.putᵀ * (A.sectors.c.R i)ᵀ * _
  rw [← transpose_mul,← transpose_mul,← transpose_mul,Matrix.mul_assoc,d.put_action,
    ← Matrix.mul_assoc,on_read,Matrix.mul_assoc]

end Block
end Holant.Layout.Network.Refinement
