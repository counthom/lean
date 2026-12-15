import Holant.TiedFocus

/-! # Tied tensors on the mixed grouping -/

open Matrix
noncomputable section
namespace Holant.Layout.Tied.Grouped
open Classical Replica Residual Network Tower Compression Compression.Sheets
variable {K M U X : Type} [Fintype K] [DecidableEq K] [Fintype M] [Fintype U]
    [Fintype X] {R : M ⊕ U → Edge} {N : X → Node R} {x : Data R N}
variable {r : Scheme K}
variable {i : X} {j : (N i).I} {s : (edgeAt N i j).I} {t : CopiesAt K ((N i).edge j)}

def stack (K : Type) [Fintype K] [DecidableEq K] (x : Data R N) :
    Data (wires K R) (nodes K N) :=
  fun z w => repeatOn K (row R N x z.1 z.2)
    ((unfoldGrid (N := N) K z.1 z.2).symm ((piece (wires K R) (nodes K N) z.1 z.2).place.symm w))

theorem rows (h : Tags R r) (x : Data R N) (i : X) (u : (N i).label.ι) :
    row (wires K R) (nodes K N) (stack K x) i u = (shape h i u).lift (row R N x i u) := by
  funext z
  exact congrArg ((shape h i u).lift (row R N x i u))
    ((piece (wires K R) (nodes K N) i u).place.symm_apply_apply z)

theorem names (h : Tags R r) (x : Data R N) :
    Names r (catalogue x) (catalogue (stack K x)) := by
  intro c hc
  obtain ⟨⟨i,u⟩,rfl⟩ := mem_listed.mp hc
  exact parallel_grid (piece R N i u) (piece (wires K R) (nodes K N) i u)
    (shape h i u) (x ⟨i,u⟩) (y := stack K x ⟨i,u⟩)
    (.named (mem_listed.mpr ⟨⟨i,u⟩,rfl⟩)) (rows h x i u)

theorem cut {A : Sq ((edgeAt N i j).V s)} (m : ReturnAt x i j s A)
    (d : Focus K R ((N i).edge j) t s) :
    ReturnAt (stack K x) i ⟨j,t⟩ (pick R _ t s)
      (A.trace ^ Fintype.card (Neighbour d.layer) • A.submatrix d.read.symm d.read.symm) := by
  obtain ⟨r,h⟩ := tags K R
  cases m with
  | cut u P p =>
    obtain ⟨Q,q,e⟩ := replicate_cut (piece R N i u) (piece (wires K R) (nodes K N) i u)
      (shape h i u) (x ⟨i,u⟩) (z := stack K x ⟨i,u⟩) (single h u d)
      (rows h x i u) (names h x) p
    erw [← e]
    exact ReturnAt.cut (x := stack K x) (i := i) (j := ⟨j,t⟩) u Q q

end Holant.Layout.Tied.Grouped
