import Holant.AtomWord
import Holant.CompactEdges

/-! # The common sector coordinates on the two ends of each edge -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Analysis
open Classical Replica Residual Measurement Holant.Layout.Path

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k : Subfield ℂ} {y : Data R N} {a : Analysis k R N y} {n : ℕ}

variable (a) (t : Valid a.closed y)

def mark (e : E) := a.closed.chosen (selected t.val) (e,true)

theorem signed_mark (d : E × Bool) : a.mark t d.1 = a.closed.chosen (selected t.val) d := by
  rcases d with ⟨e,b⟩
  cases b
  · exact t.property e
  rfl

theorem marked (i : X) (j : (N i).I) : a.mark t ((N i).edge j) = (N i).sector (t.val i).val j :=
  (a.signed_mark t (toward R N i j)).trans (a.closed.at_slot t.val i j)

abbrev pieceAt (e : E) : Piece R := ⟨e,a.mark t e⟩

abbrev Cells (n : ℕ) (e : E) := a.Product n (a.pieceAt t e)

def columns (a : Analysis k R N y) (n : ℕ) (u : Piece R) :=
  (R u.1).sectors.E u.2 * (a.chart n u).basis.cols

theorem columns_frame (a : Analysis k R N y) (n : ℕ) (u : Piece R) :
    Frame (a.columns n u) := ((R u.1).sectors.frame _).comp (a.chart n u).basis.frame

def align (a : Analysis k R N y) (n : ℕ) {e : E} {r s : (R e).sectors.I} (h : r = s) :
    a.Product n ⟨e,r⟩ ≃ a.Product n ⟨e,s⟩ := Equiv.cast (congrArg (fun x => a.Product n ⟨e,x⟩) h)

theorem column_side (a : Analysis k R N y) (n : ℕ) {e : E} {r s : (R e).sectors.I}
    (h : r = s) (b : Bool) (x : (R e).port.ι) (z : a.Product n ⟨e,r⟩) :
    Closed.sideMatrix (a.columns n ⟨e,r⟩) b x z =
      ((R e).sectors.target s b * (a.basis n ⟨e,s⟩ b).cols) x (a.align n h z) := by
  subst s
  cases b
  · change bar ((R e).sectors.E r * (a.chart n ⟨e,r⟩).basis.cols) x z =
      (bar ((R e).sectors.E r) * bar (a.chart n ⟨e,r⟩).basis.cols) x z
    rw [bar.mul]
  rfl

def atWord (n : ℕ) (i : X) (z : ∀ j, a.Cells t n ((N i).edge j)) : a.tuple n (t.val i) :=
  fun p => a.align n (a.marked t i p.1) (z p.1) p.2

def compactRow (n : ℕ) (i : X) (z : ∀ j, a.Cells t n ((N i).edge j)) :=
  a.components n (t.val i) (a.atWord t n i z)

theorem full_compact (n : ℕ) (i : X) :
    Network.full R N y i (t.val i).val =
      across (Closed.sides (fun e => a.columns n (a.pieceAt t e)) N i) *ᵥ a.compactRow t n i := by
  let U := fun j => a.basis n (site (t.val i) j) ((N i).sign j)
  let v := row R N y i (t.val i).val
  have he := recover_entries U v
  have h0 := congrArg (fun w => across (target R N i (t.val i).val) *ᵥ w) he
  rw [mulVec_mulVec,across_mul] at h0
  refine h0.symm.trans ?_
  funext x
  symm
  apply Fintype.sum_equiv (Equiv.piCongrRight fun j => a.align n (a.marked t i j))
  intro z
  refine congrArg₂ (· * ·) ?_ rfl
  exact Finset.prod_congr rfl fun j _ => a.column_side n (a.marked t i j) _ _ _

abbrev edgeTuple (n : ℕ) (z : ∀ e, a.Cells t n e) (i : X) :=
  a.atWord t n i (fun j => z ((N i).edge j))

theorem sum_edges (n : ℕ) :
    numerical y (selected t.val) = ∑ z : ∀ e, a.Cells t n e,
      ∏ i, a.components n (t.val i) (a.edgeTuple t n z i) := by
  unfold numerical selected
  simp_rw [a.full_compact t n]
  exact a.closed.compact (fun e => a.columns n (a.pieceAt t e))
    (fun e => a.columns_frame n _) (a.compactRow t n)

end Holant.Layout.Network.Analysis
