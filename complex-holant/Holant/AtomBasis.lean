import Holant.GraphAssignment

/-!
# Dual frames on the two ends of the same wire

The physical pairing is bilinear. The columns on the second end must
therefore be conjugated. The corresponding factor algebra is transposed.
-/

open Matrix
noncomputable section
namespace Holant.Residual
open Classical Measurement

variable {P I : Type} [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]
  {D : I → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  {T : ∀ i, TraceEmbedding (D i) P}

omit [∀ i, DecidableEq (D i)] [Fintype I] [∀ i, Fintype (D i)] in
theorem axis_bar (i : I) (M : Sq (D i)) : bar (axis i M) = axis i (bar M) := by
  ext x y
  simp [axis,bar.entry]
  split <;> simp

def TensorFrame.reverse (U : TensorFrame T)
    (h : ∀ i M, ((T i).repr M)ᴴ = (T i).repr Mᴴ) :
    TensorFrame (fun i => dualEmbedding (T i)) where
  cols := bar U.cols
  frame := U.frame.conjugate
  full := by
    rw [← bar.adj,← bar.mul,U.full]
    ext x y
    simp [bar.entry,one_apply]
  axes i M := by
    have e := congrArg bar (U.axes i (bar M))
    rw [bar.mul,bar.mul,axis_bar,bar.twice] at e
    have g : bar ((T i).repr (bar M)) = (dualEmbedding (T i)).repr M := by
      change ((T i).repr (bar M))ᴴᵀ = ((T i).repr Mᵀ)ᵀ
      rw [h,show (bar M)ᴴ = Mᵀ from by ext; simp [bar.entry]]
    rw [g] at e
    exact e

end Holant.Residual

namespace Holant.Layout.Network.Analysis
open Classical Replica Residual Measurement Holant.Layout.Path

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k : Subfield ℂ} {y : Data R N} (a : Analysis k R N y) (n : ℕ)

abbrev rootAt (u : Piece R) (b : Bool) : Root R := ⟨(u.1,b),u.2⟩
abbrev axisAt (u : Piece R) := a.Atom (rootAt u true) n
abbrev Strand := Σ u, a.axisAt n u

def chart (u : Piece R) := (a.atom_frame (rootAt u true) n).some

abbrev dim (q : a.Strand n) := (a.chart n q.1).dim q.2
abbrev Product (u : Piece R) := ∀ j, (a.chart n u).dim j

variable {a n}

def atSign (u : Piece R) (b : Bool) : a.axisAt n u ≃ a.Atom (rootAt u b) n := by
  cases b
  · exact ⟨flipAt,flipAt,fun _ => rfl,fun _ => rfl⟩
  exact Equiv.refl _

def dart (q : a.Strand n) (b : Bool) : a.Darts n := ⟨rootAt q.1 b, atSign q.1 b q.2⟩

theorem flip_dart (q : a.Strand n) (b : Bool) : flip (dart q b) = dart q (!b) := by
  cases b <;> rfl

theorem dart_inj (b : Bool) : Function.Injective (fun q : a.Strand n => dart q b) := by
  rintro ⟨u,i⟩ ⟨v,j⟩ h
  have he := congrArg (fun r : a.Darts n => (⟨r.1.1.1,r.1.2⟩ : Piece R)) h
  change u = v at he
  subst v
  exact congrArg (Sigma.mk u) ((atSign _ _).injective (eq_of_heq (Sigma.mk.inj h).2))

end Holant.Layout.Network.Analysis
