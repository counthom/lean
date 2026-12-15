import Holant.StrandMatch

/-! # The sum on the two signed ends is the given retract -/

open Matrix
noncomputable section
namespace Holant.Layout.Strand
open Classical Replica Residual Reversed Tower Network

variable {E X : Type} {W : E → Port}
open Measurement

variable {p q r : Port} {k : Subfield ℂ} {Γ : Menu}

namespace Match

variable {f : Factors} (m : Match p f)

theorem positive : m.system.converter true = m.J := by
  have e (s : f.S) : m.system.component true s = f.mark s * m.J := by
    change f.put s * (f.read s * m.J) = _
    rw [← Matrix.mul_assoc,f.put_read]
  rw [System.converter]
  simp_rw [e]
  rw [← Matrix.sum_mul,← m.image,Matrix.mul_assoc,m.retract,Matrix.mul_one]

theorem negative : m.system.converter false = m.Rᵀ := by
  have e (s : f.S) : m.system.component false s = (m.R * f.mark s)ᵀ := by
    change across (fun j => ((f.localCuts j).cuts.R s)ᵀ) * (m.R * f.put s)ᵀ = _
    rw [← across_transpose,← transpose_mul,Matrix.mul_assoc,← f.put_read]
    rfl
  rw [System.converter]
  simp_rw [e]
  rw [← transpose_sum,← Matrix.mul_sum,← m.image,← Matrix.mul_assoc,m.retract,Matrix.one_mul]

theorem bond : (m.system.converter true)ᵀ * m.system.converter false = 1 := by
  rw [m.positive,m.negative,← transpose_mul,m.retract,transpose_one]

end Match

/-- A single physical output bundle with signed packings of its factors. -/
structure Realization (p : Port) (f : Factors) {A : Type} [Fintype A] (a : Bundle A) where
  place : f.A ≃ A
  law : ∀ b {X : Type} (x : X → f.A),
    marks (a.side b) (fun i => place (x i)) =
    ∑ j, marks ((f.part j).wire.side b) (fun i => x i j)
  P : f.S → Sq A
  coord : ∀ s, (P s).submatrix place place = f.mark s
  L : Matrix A p.ι ℂ
  B : Matrix p.ι A ℂ
  retract : B * L = 1
  image : L * B = ∑ s, P s

namespace Realization
variable {f : Factors} {A : Type} [Fintype A] {a : Bundle A} (u : Realization p f a)

def map : Match p f where
  J := u.L.submatrix u.place id
  R := u.B.submatrix id u.place
  retract := by rw [submatrix_mul_equiv,u.retract,submatrix_id_id]
  image := by
    change u.L.submatrix u.place (Equiv.refl _) * u.B.submatrix (Equiv.refl _) u.place = _
    rw [submatrix_mul_equiv,u.image]
    ext x y
    simp only [submatrix_apply,Matrix.sum_apply,← u.coord]

def packing (b : Bool) : Packing (u.map.system.outputs b) :=
  ⟨A,a.side b,u.place,u.law b⟩

theorem projection (s : f.S) : u.map.whole.P s = u.B * u.P s * u.L := by
  change u.B.submatrix id u.place * f.mark s * u.L.submatrix u.place id = _
  rw [← u.coord,submatrix_mul_equiv,submatrix_mul_equiv,submatrix_id_id]

theorem legal (shown : Shown k Γ a u.P) (h : HasMap k Γ a p.wire u.L)
    (g : HasMap k Γ p.wire a u.B) :
    u.map.system.Legal k Γ := by
  refine ⟨?_,fun b => ⟨u.packing b,?_⟩,u.map.bond⟩
  · obtain ⟨l,r,v⟩ := shown
    have e : u.map.system.whole.P = fun s => u.B * u.P s * u.L := funext u.projection
    rw [e]
    exact ⟨l,r,v.coordinates g h⟩
  cases b
  · rw [u.map.negative]
    apply (actual g.transpose).same
    rintro ⟨i,j⟩
    change u.B j i = u.B j (u.place (u.place.symm i))
    rw [Equiv.apply_symm_apply]
  rw [u.map.positive]
  apply (actual h).same
  rintro ⟨i,j⟩
  change u.L i j = u.L (u.place (u.place.symm i)) j
  rw [Equiv.apply_symm_apply]

end Realization
end Holant.Layout.Strand
