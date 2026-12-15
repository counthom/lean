import Holant.TiedImages

/-!
# Networks with shared vertex labels on several copies

The new edges have separate physical names. The label type at each
vertex is unchanged and the same sector choice is made on every sheet.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Tied
open Classical Replica Residual Network
variable {E X K : Type} [Fintype K] [DecidableEq K] [Fintype E] [Fintype X]
    {R : E → Edge} {N : X → Node R} {x : Data R N}

abbrev edges (K : Type) (R : E → Edge) (e : K × E) := R e.2

abbrev nodes (K : Type) [Fintype K] [DecidableEq K] (N : X → Node R) (i : X) :
    Node (edges K R) where
  label := (N i).label
  I := K × (N i).I
  edge z := (z.1,(N i).edge z.2)
  sign z := (N i).sign z.2
  sector t z := (N i).sector t z.2

def copies (K : Type) [Fintype K] [DecidableEq K] (x : Data R N) :
    Data (edges K R) (nodes K N) :=
  fun z w => repeatOn K (row R N x z.1 z.2)
    ((piece (edges K R) (nodes K N) z.1 z.2).place.symm w)

theorem rows (K : Type) [Fintype K] [DecidableEq K] (x : Data R N)
    (i : X) (t : (N i).label.ι) :
    row (edges K R) (nodes K N) (copies K x) i t = repeatOn K (row R N x i t) := by
  funext z
  exact congrArg (repeatOn K (row R N x i t))
    ((piece (edges K R) (nodes K N) i t).place.symm_apply_apply z)

def Tags (R : E → Edge) (r : Scheme K) :=
  ∀ z, r (namedSite (localType R) z) =
    Image.separate (fun k : K => small (edges K R) (k,z.1) z.2)

theorem tags (K : Type) [Fintype K] (R : E → Edge) :
    ∃ r : Scheme K, Tags R r :=
  assign_images (W := localType R) (fun z =>
    Image.separate (fun k : K => small (edges K R) (k,z.1) z.2))

def separateShape {r : Scheme K} (h : Tags R r) (i : X) (t : (N i).label.ι) :
    Shape r (word R N i t) (word (edges K R) (nodes K N) i t) where
  grid := Equiv.refl _
  law f := by
    rw [Fintype.sum_prod_type,Finset.sum_comm,bind_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    let z : Piece R := ⟨(N i).edge j,(N i).sector t j⟩
    exact (Image.marks (A := localType R z) (fun k : K => small (edges K R) (k,z.1) z.2) ((N i).sign j) (fun x k => f x (k,j))).symm.trans
      (Image.on_fresh (W := localType R) z ((N i).sign j) (fun x k => f x (k,j)) (h z)).symm

theorem names {r : Scheme K} (h : Tags R r) (x : Data R N) :
    Names r (catalogue x) (catalogue (copies K x)) := by
  intro c hc
  obtain ⟨⟨i,t⟩,rfl⟩ := mem_listed.mp hc
  exact parallel_grid (piece R N i t) (piece (edges K R) (nodes K N) i t)
    (separateShape h i t) (x ⟨i,t⟩) (y := copies K x ⟨i,t⟩)
    (.named (mem_listed.mpr ⟨⟨i,t⟩,rfl⟩)) (rows K x i t)

end Holant.Layout.Tied
