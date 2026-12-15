import Holant.CoarseChange

/-! # Recombination of a finer set of exposed local labels -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Refinement
open Classical Replica Residual Compression
variable {E X : Type} [Fintype E] [Fintype X] {R A : E → Edge} {N : X → Node R}
    {k : Subfield ℂ} {Γ : Menu}

abbrev BlocksOf (R A : E → Edge) := ∀ i s, Block (A i) ((R i).sectors.V s)

variable (d : BlocksOf R A) (p : LabelsFor k Γ A (layout N))
    {x y : Data A p.node}

def selectors (N : X → Node R) (i : X) (t : (N i).label.ι) (j : (N i).I) :=
  (d ((N i).edge j) ((N i).sector t j)).take ((N i).sign j)

def extract (N : X → Node R) (w : State (physicalTypes A) (layout N)) : Data R N :=
  fun z => (across (selectors d N z.1 z.2) *ᵥ tensor w z.1) ∘ (piece R N z.1 z.2).place.symm

def merge (x : Data A p.node) := extract d N (collapse x)

theorem extracted (w : State (physicalTypes A) (layout N)) (i : X) (t : (N i).label.ι) :
    row R N (extract d N w) i t = across (selectors d N i t) *ᵥ tensor w i := by
  funext a
  exact congrArg (across (selectors d N i t) *ᵥ tensor w i)
    ((piece R N i t).place.symm_apply_apply a)

def includeAt (i : X) (t : (N i).label.ι) (b : (p.node i).label.ι) (j : (N i).I) :=
  selectors d N i t j * source A p.node i b j

theorem merge_row (x : Data A p.node) (i : X) (t : (N i).label.ι) :
    row R N (merge d p x) i t = ∑ b, across (includeAt d p i t b) *ᵥ row A p.node x i b := by
  rw [merge,extracted,collapse,tensor_pack,mulVec_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [original,mulVec_mulVec,across_mul]
  rfl

theorem all_rows {x y : Data R N} (h : ∀ i t, row R N x i t = row R N y i t) : x = y := by
  funext z a
  obtain ⟨i,t⟩ := z
  obtain ⟨v,rfl⟩ := (piece R N i t).place.surjective a
  exact congrFun (h i t) v

end Holant.Layout.Network.Refinement
