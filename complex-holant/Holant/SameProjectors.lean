import Holant.BankFull

/-!
# Changing the coordinates and names of a family of sectors

Only the set of matrices matters for fullness. The bases on the images
can have different index types and need not be mutually adjoint.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Refinement
open Classical Replica Residual Compression Tower Strand
variable {p : Port} {C T : Sectors p.ι}

def Contains (C T : Sectors p.ι) := ∀ j, ∃ i, C.P i = T.P j

def reindexBlock (h : Contains (p := p) C T) (i : C.I) :
    Block ⟨p,T⟩ (C.V i) where
  put := C.c.E i
  read := C.c.R i
  retract := C.laws.retract i
  stable j := by
    obtain ⟨u,e⟩ := h j
    change ∃ z : ℂ, C.c.E i * C.c.R i * T.P j = z • T.P j ∧
      T.P j * (C.c.E i * C.c.R i) = z • T.P j
    rw [← e]
    exact (Block.self ⟨p,C⟩ i).stable u

theorem read_self (i : T.I) (b : Bool) :
    sectorRead T i b * T.source i b = 1 := by
  have a := (same ⟨p,T⟩ i b).here

  exact (Matrix.one_mul _).symm.trans a

theorem read_else (i j : T.I) (b : Bool) (g : j ≠ i) :
    sectorRead T i b * T.source j b = 0 := by
  have a := (same ⟨p,T⟩ i b).away j g

  exact (Matrix.one_mul _).symm.trans a

def readBlock (h : Contains (p := p) C T) (u : T.I) (b : Bool) (s : C.I)
    (e : C.P s = T.P u) : Reader (reindexBlock h s) u b where
  left := sectorRead T u b * C.source s b
  here := by
    change sectorRead T u b * C.source s b * (sectorRead C s b * T.source u b) = 1
    have q : sectorMask C b s = sectorMask T b u := by simp only [sectorMask,e]
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (C.source s b),sector_retract,q,
      ← sector_retract,Matrix.mul_assoc (T.source u b),read_self,Matrix.mul_one,read_self]
  away j g := by
    change sectorRead T u b * C.source s b * (sectorRead C s b * T.source j b) = 0
    have q : sectorMask C b s = sectorMask T b u := by simp only [sectorMask,e]
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (C.source s b),sector_retract,q,
      ← sector_retract,Matrix.mul_assoc (T.source u b),read_else u j b g,Matrix.mul_zero,Matrix.mul_zero]

end Holant.Layout.Network.Refinement
