import Holant.TiedGrouped

/-! # The mixed grouping gives one legitimate replacement of the wire types -/

open Matrix
noncomputable section
namespace Holant.Layout.Tied.Grouped
open Classical Replica Residual Network Tower Compression Compression.Sheets
variable {K M U X : Type} [Fintype K] [DecidableEq K] [Fintype M] [Fintype U]
    [Fintype X] {R : M ⊕ U → Edge} {N : X → Node R} {x : Data R N}
variable {r : Scheme K}

theorem split_marks (h : Tags R r) (e : M ⊕ U) (s : (R e).sectors.I)
    (b : Bool) {Z : Type} (f : Z → K → (R e).sectors.V s) :
    (∑ t : CopiesAt K e, Layout.marks ((small (wires K R) (Sheets.edge e t)
       (pick R e t s)).side b) (fun z => split K R e s (f z) t)) =
      (Layout.marks ((small R e s).side b) (fun z : Z × K => f z.1 z.2)).bind (replace r) := by
  refine Eq.trans ?_ (Image.on_fresh (W := localType R) ⟨e,s⟩ b f (h ⟨e,s⟩)).symm
  cases e with
  | inl i =>
    have : Unique (CopiesAt K (Sum.inl (β := U) i)) := inferInstanceAs (Unique Unit)
    rw [Fintype.sum_unique]
    rfl
  | inr i =>
    exact (Image.marks (A := (R (.inr i)).sectors.V s)
      (fun k : K => small (wires K R) (.inr (k,i)) s) b f).symm

def unfoldGrid (K : Type) [Fintype K] [DecidableEq K] (i : X) (t : (N i).label.ι) :
    (∀ a, Grid K (letter R N i t) a) ≃ (∀ z, letter (wires K R) (nodes K N) i t z) where
  toFun f a := split K R ((N i).edge a.1) ((N i).sector t a.1) (fun k => f (k,a.1)) a.2
  invFun v a := (split K R ((N i).edge a.2) ((N i).sector t a.2)).symm
    (fun z => v ⟨a.2,z⟩) a.1
  left_inv f := funext (fun a => congrFun ((split K R ((N i).edge a.2) ((N i).sector t a.2)).symm_apply_apply (fun k => f (k,a.2))) a.1)
  right_inv v := funext (fun a => congrFun ((split K R ((N i).edge a.1) ((N i).sector t a.1)).apply_symm_apply (fun z => v ⟨a.1,z⟩)) a.2)

def shape (h : Tags R r) (i : X) (t : (N i).label.ι) :
    Shape r (word R N i t) (word (wires K R) (nodes K N) i t) where
  grid := unfoldGrid K i t
  law f := by
    refine (Fintype.sum_sigma (fun z : Σ j, CopiesAt K ((N i).edge j) =>
      Layout.marks (word (wires K R) (nodes K N) i t z) (fun x => unfoldGrid K i t (f x) z))).trans ?_
    rw [bind_sum]
    exact Finset.sum_congr rfl fun j _ =>
      split_marks h ((N i).edge j) ((N i).sector t j) ((N i).sign j)
        (fun z k => f z (k,j))

end Holant.Layout.Tied.Grouped
