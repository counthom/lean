import Holant.EdgeEntry

/-!
# Changing the coordinates at every incidence of a finite graph

Each vertex sum is expanded once. All subsequent edge contractions
are ordinary bilinear products, including at the ends of self-loops.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Network
open Classical Replica Residual

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {U : ∀ i, (N i).I → Type} [∀ i j, Fintype (U i j)]

abbrev Array (R : E → Edge) (N : X → Node R) :=
  ∀ i, (∀ j, endpoint R N i j) → ℂ

def contraction (R : E → Edge) (N : X → Node R) (F : Array R N) :=
  ∑ z : ∀ e, (R e).port.ι, ∏ i, F i (fun j => z ((N i).edge j))

abbrev Frames (R : E → Edge) (N : X → Node R) (U : ∀ i, (N i).I → Type) :=
  ∀ i j, Matrix (endpoint R N i j) (U i j) ℂ

def vectors (L : Frames R N U) (t : ∀ i j, U i j) : Closed.Profiles R N :=
  fun p r => L p.1 p.2 r (t p.1 p.2)

variable (c : Closed R N)

theorem Closed.expand (L : Frames R N U) (F : ∀ i, (∀ j, U i j) → ℂ) :
    contraction R N (fun i => across (L i) *ᵥ F i) =
      ∑ t : ∀ i j, U i j, (∏ i, F i (t i)) * c.bonds (vectors L t) := by
  let G (z : ∀ e, (R e).port.ι) (i : X) (t : ∀ j, U i j) :=
    F i t * ∏ j, L i j (z ((N i).edge j)) (t j)
  have he (z : ∀ e, (R e).port.ι) (i : X) :
      (across (L i) *ᵥ F i) (fun j => z ((N i).edge j)) = ∑ t, G z i t := by
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [contraction]
  simp_rw [he,fun z => Fintype.prod_sum (G z)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← c.contract,Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => Finset.prod_mul_distrib

include c in
theorem Closed.same (L J : Frames R N U) (F : ∀ i, (∀ j, U i j) → ℂ) (g : Change)
    (h : ∀ i j, g.matrix (boundary R N i j) * L i j = J i j) :
    contraction R N (fun i => across (J i) *ᵥ F i) =
      contraction R N (fun i => across (L i) *ᵥ F i) := by
  rw [c.expand,c.expand]
  refine Finset.sum_congr rfl fun t _ => congrArg (_ * ·) (c.invariant _ _ g ?_)
  rintro ⟨i,j⟩
  funext r
  exact congrArg (fun M => M r (t i j)) (h i j).symm

end Holant.Layout.Network
