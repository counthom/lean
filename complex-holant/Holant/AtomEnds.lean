import Holant.AtomBasis
import Holant.ResidualMatching
import Holant.ResidualDarts

/-! # The factors at the ends of a vertex word -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Analysis
open Classical Replica Residual Measurement Holant.Layout.Path

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k : Subfield ℂ} {y : Data R N} {a : Analysis k R N y} {n : ℕ}

def representation (u : Piece R) (b : Bool) (p : a.axisAt n u) :
    TraceEmbedding ((a.chart n u).dim p) (Space (rootAt u b)) :=
  if b then (a.chart n u).T p else dualEmbedding ((a.chart n u).T p)

theorem represents (q : a.Strand n) (b : Bool) :
    Realizes (representation q.1 b q.2) (part (dart q b)) := by
  cases b
  · change Realizes _ (part (flip (dart q true)))
    rw [flip_part]
    exact ((a.chart n q.1).represents q.2).dual
  exact (a.chart n q.1).represents q.2

def basis (a : Analysis k R N y) (n : ℕ) (u : Piece R) (b : Bool) :
    TensorFrame (fun p : a.axisAt n u => representation u b p) := by
  cases b
  · exact (a.chart n u).basis.reverse (fun p => ((a.chart n u).represents p).adjoint)
  exact (a.chart n u).basis

abbrev site {i : X} (t : Active y i) (j : (N i).I) : Piece R :=
  ⟨(N i).edge j,(N i).sector t.val j⟩

abbrev LocalEnd (a : Analysis k R N y) (n : ℕ) {i : X} (t : Active y i) :=
  Σ j, a.axisAt n (site t j)

variable {i : X} {t : Active y i}

abbrev key (p : a.LocalEnd n t) : a.Strand n := ⟨site t p.1,p.2⟩

def tip (p : a.LocalEnd n t) := dart (key p) ((N i).sign p.1)

theorem tip_slot {p q : a.LocalEnd n t} (e : (tip p).1.1 = (tip q).1.1) : p.1 = q.1 :=
  eq_of_heq (Sigma.mk.inj (a.closed.injective (a₁ := ⟨i,p.1⟩) (a₂ := ⟨i,q.1⟩) e)).2

theorem tip_injective : Function.Injective (fun p : a.LocalEnd n t => tip p) := by
  rintro ⟨j,p⟩ ⟨l,q⟩ he
  have eq : j = l := tip_slot (congrArg (fun r : a.Darts n => r.1.1) he)
  subst l
  exact congrArg (Sigma.mk j) (eq_of_heq (Sigma.mk.inj (dart_inj _ he)).2)

def components (a : Analysis k R N y) (n : ℕ) {i : X} (t : Active y i) :
    (∀ p : a.LocalEnd n t, a.dim n (key p)) → ℂ :=
  Residual.entries (fun j => a.basis n (site t j) ((N i).sign j)) (row R N y i t.val)

theorem components_ne (a : Analysis k R N y) (n : ℕ) {i : X} (t : Active y i) :
    a.components n t ≠ 0 :=
  entries_ne (fun j => a.basis n (site t j) ((N i).sign j)) t.property

end Holant.Layout.Network.Analysis
