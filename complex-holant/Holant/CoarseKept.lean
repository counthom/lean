import Holant.CoarseOrbit

/-! # Recovering a retained sector from a coarse block -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Refinement
open Classical Replica Residual Tower
variable {A : Edge} {T : Type} [Fintype T] [DecidableEq T]
variable (d : Block A T)

structure Reader (d : Block A T) (s : A.sectors.I) (b : Bool) where
  left : Matrix (A.sectors.V s) T ℂ
  here : left * (d.take b * A.sectors.source s b) = 1
  away : ∀ t, t ≠ s → left * (d.take b * A.sectors.source t b) = 0

def same (A : Edge) (s : A.sectors.I) (b : Bool) : Reader (Block.self A s) s b where
  left := 1
  here := by
    rw [Matrix.one_mul]
    cases b
    · exact (transpose_mul _ _).symm.trans ((congrArg Matrix.transpose
        (A.sectors.laws.retract s)).trans transpose_one)
    exact A.sectors.laws.retract s
  away t h := by
    rw [Matrix.one_mul]
    cases b
    · exact (transpose_mul _ _).symm.trans ((congrArg Matrix.transpose
        (A.sectors.laws.between h)).trans transpose_zero)
    exact A.sectors.laws.between h.symm

namespace Reader
variable {d} {s : A.sectors.I} {b : Bool} (q : Reader d s b)
    (L : Sq (A.sectors.V s))

def extend : Sq T := (d.take b * A.sectors.source s b) * L * q.left

theorem inject (h : q.extend L = 0) : L = 0 := by
  have g := congrArg (fun M => q.left * M * (d.take b * A.sectors.source s b)) h
  simp only [extend,← Matrix.mul_assoc,q.here,Matrix.one_mul,Matrix.mul_zero,Matrix.zero_mul] at g
  rwa [Matrix.mul_assoc,Matrix.mul_assoc L,q.here,Matrix.mul_one] at g

theorem kill {Y : Type} (t : A.sectors.I)
    (M : Matrix (A.sectors.V t) Y ℂ)
    (z : ∀ h : t = s,
      L * (M.submatrix (Equiv.cast (congrArg A.sectors.V h.symm)) id) = 0) :
    q.extend L * (d.take b * A.sectors.source t b) * M = 0 := by
  rw [extend,Matrix.mul_assoc _ q.left]
  by_cases e : t = s
  · subst t
    have a : L * M = 0 := z rfl
    rw [q.here,Matrix.mul_one,Matrix.mul_assoc,a,Matrix.mul_zero]
  rw [q.away t e,Matrix.mul_zero,Matrix.zero_mul]

end Reader
end Holant.Layout.Network.Refinement
