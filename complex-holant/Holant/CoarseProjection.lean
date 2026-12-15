import Holant.PhaseLayers

/-!
# Union of blocks at a physical edge

The old sector is a union of new sectors. Its coordinates can be
oblique. No compatibility between inner products is required.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Refinement
open Classical Replica Residual Tower
variable {A : Edge} {T : Type} [Fintype T] [DecidableEq T]

structure Block (A : Edge) (T : Type) [Fintype T] [DecidableEq T] where
  put : Matrix A.port.ι T ℂ
  read : Matrix T A.port.ι ℂ
  retract : read * put = 1
  stable : ∀ i, ∃ z : ℂ, put * read * A.sectors.P i = z • A.sectors.P i ∧
    A.sectors.P i * (put * read) = z • A.sectors.P i

namespace Block

def self (A : Edge) (s : A.sectors.I) : Block A (A.sectors.V s) where
  put := A.sectors.c.E s
  read := A.sectors.c.R s
  retract := A.sectors.laws.retract s
  stable i := by
    rw [A.sectors.laws.proj]
    by_cases h : s = i
    · subst i
      refine ⟨1,?_⟩
      rw [one_smul,← A.sectors.laws.proj,Matrix.mul_assoc,← Matrix.mul_assoc
        (A.sectors.c.R s),A.sectors.laws.retract,Matrix.one_mul]
      exact ⟨rfl,rfl⟩
    exact ⟨0,by rw [A.sectors.laws.off _ _ h,A.sectors.laws.off _ _ (Ne.symm h),zero_smul]; exact ⟨rfl,rfl⟩⟩

variable (d : Block A T)

theorem commute (X : Blocks A.sectors.V) :
    d.put * d.read * Tower.assemble A.sectors.c X =
      Tower.assemble A.sectors.c X * (d.put * d.read) := by
  change _ * (∑ i, insertBlock A.sectors.c i (X i)) =
    (∑ i, insertBlock A.sectors.c i (X i)) * _
  rw [Matrix.mul_sum,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  let Y := insertBlock A.sectors.c i (X i)
  have l : A.sectors.P i * Y = Y := by
    rw [← A.sectors.laws.unit]
    exact (A.sectors.laws.mul _ _ _).trans (congrArg _ (Matrix.one_mul _))
  have r : Y * A.sectors.P i = Y := by
    rw [← A.sectors.laws.unit]
    exact (A.sectors.laws.mul _ _ _).trans (congrArg _ (Matrix.mul_one _))
  obtain ⟨z,p,q⟩ := d.stable i
  change _ * Y = Y * _
  calc
    _ = d.put * d.read * (A.sectors.P i * Y) := by rw [l]
    _ = z • Y := by rw [← Matrix.mul_assoc,p,Matrix.smul_mul,l]
    _ = Y * A.sectors.P i * (d.put * d.read) := by rw [Matrix.mul_assoc,q,Matrix.mul_smul,r]
    _ = Y * (d.put * d.read) := by rw [r]

end Block
end Holant.Layout.Network.Refinement
