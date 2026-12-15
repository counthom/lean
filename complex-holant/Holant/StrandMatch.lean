import Holant.StrandExpansion

/-! # A retract onto the matched sectors gives the whole input cut basis -/

open Matrix
noncomputable section
namespace Holant.Layout.Strand
open Classical Replica Residual Reversed Tower Network

variable {E X : Type} {W : E → Port}
open Measurement

variable {p q r : Port} {k : Subfield ℂ} {Γ : Menu}

namespace Factors
variable (f : Factors)
abbrev A := ∀ j, (f.part j).ι
abbrev D (s : f.S) := ∀ j, f.V j s
def mark (s : f.S) : Sq f.A := across (fun j => (f.localCuts j).P s)
def put (s : f.S) : Matrix f.A (f.D s) ℂ := across (fun j => (f.localCuts j).cuts.E s)
def read (s : f.S) : Matrix (f.D s) f.A ℂ := across (fun j => (f.localCuts j).cuts.R s)

theorem read_put (s : f.S) : f.read s * f.put s = 1 := by
  simp only [read,put,across_mul,fun j => (f.localCuts j).laws.retract s,across_one]

theorem put_read (s : f.S) : f.put s * f.read s = f.mark s := by
  simp only [read,put,mark,across_mul,fun j => (f.localCuts j).laws.proj s]

theorem off (s t : f.S) (h : s ≠ t) : f.read s * f.put t = 0 := by
  rw [read,put,across_mul]
  ext u v
  obtain ⟨j⟩ := f.nk
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by exact congrArg (fun M => M (u j) (v j)) ((f.localCuts j).laws.between h))

theorem right (s : f.S) : (∑ t, f.mark t) * f.put s = f.put s := by
  rw [Matrix.sum_mul,Finset.sum_eq_single s]
  · rw [← f.put_read,Matrix.mul_assoc,f.read_put,Matrix.mul_one]
  · intro t _ h
    rw [← f.put_read,Matrix.mul_assoc,f.off t s h,Matrix.mul_zero]
  · simp

theorem left (s : f.S) : f.read s * ∑ t, f.mark t = f.read s := by
  rw [Matrix.mul_sum,Finset.sum_eq_single s]
  · rw [← f.put_read,← Matrix.mul_assoc,f.read_put,Matrix.one_mul]
  · intro t _ h
    rw [← f.put_read,← Matrix.mul_assoc,f.off s t h.symm,Matrix.zero_mul]
  · simp

end Factors

structure Match (p : Port) (f : Factors) where
  J : Matrix f.A p.ι ℂ
  R : Matrix p.ι f.A ℂ
  retract : R * J = 1
  image : J * R = ∑ t, f.mark t

namespace Match

variable {f : Factors} (m : Match p f)

def whole : Decomposition p.ι f.D where
  P s := m.R * f.mark s * m.J
  cuts := ⟨fun s => m.R * f.put s,fun s => f.read s * m.J⟩
  laws := by
    constructor
    · intro s
      change f.read s * m.J * (m.R * f.put s) = 1
      rw [Matrix.mul_assoc,← Matrix.mul_assoc m.J,m.image,f.right,f.read_put]
    · intro s
      change m.R * f.put s * (f.read s * m.J) = _
      rw [← Matrix.mul_assoc,Matrix.mul_assoc m.R,f.put_read]
    intro i j h
    have e : f.mark i * m.J * (m.R * f.mark j) = 0 := by
      rw [← f.put_read,← f.put_read j,Matrix.mul_assoc,← Matrix.mul_assoc m.J,m.image,
        ← Matrix.mul_assoc _ (f.put j),f.right,← Matrix.mul_assoc,Matrix.mul_assoc _ (f.read i),
        f.off i j h,Matrix.mul_zero,Matrix.zero_mul]
    rw [Matrix.mul_assoc] at e
    rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc _ _ m.J,
      ← Matrix.mul_assoc (f.mark i),e,Matrix.zero_mul,Matrix.mul_zero]
  total := by
    rw [← Matrix.sum_mul,← Matrix.mul_sum,← m.image,← Matrix.mul_assoc,m.retract,
      Matrix.one_mul,m.retract]

abbrev system : System p where
  toFactors := f
  whole := m.whole

end Match
end Holant.Layout.Strand
