import Holant.Contraction

/-!
# Contracting a graph in smaller orthonormal coordinates

Each column has one copy on the positive incidence and its complex
conjugate on the negative one. Their bilinear pairing enforces equality.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Closed
open Classical Replica Residual

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {D : E → Type} (c : Closed R N)

abbrev Ends (N : X → Node R) (D : E → Type) := ∀ i j, D ((N i).edge j)

def indices (t : Ends N D) := c.byEdge (D := D) (fun p => t p.1 p.2)

def duplicate (N : X → Node R) (x : ∀ e, D e) : Ends N D := fun i j => x ((N i).edge j)

omit [Fintype E] [Fintype X] in
theorem indices_duplicate (x : ∀ e, D e) (u : E × Bool) :
    c.indices (duplicate N x) u = x u.1 := by
  obtain ⟨p,rfl⟩ := c.surjective u
  erw [indices,byEdge_apply]
  rfl

omit [Fintype E] [Fintype X] in
theorem duplicate_indices (t : Ends N D) (h : ∀ e, c.indices t (e,true) = c.indices t (e,false)) :
    duplicate N (fun e => c.indices t (e,true)) = t := by
  funext i j
  have he (u : E × Bool) : c.indices t (u.1,true) = c.indices t u := by
    rcases u with ⟨e,b⟩
    cases b
    · exact h e
    rfl
  exact (he (address R N ⟨i,j⟩)).trans (c.byEdge_apply (D := D) (fun p => t p.1 p.2) ⟨i,j⟩)

def sideMatrix {A B : Type} (L : Matrix A B ℂ) (b : Bool) := if b then L else bar L

variable (L : ∀ e, Matrix (Domain R e) (D e) ℂ)

def sides (N : X → Node R) : Frames R N (fun i j => D ((N i).edge j)) :=
  fun i j => sideMatrix (L ((N i).edge j)) ((N i).sign j)

omit [Fintype E] [Fintype X] in
theorem at_side (t : Ends N D) (u : E × Bool) (r : Domain R u.1) :
    c.profile (vectors (sides L N) t) u r = sideMatrix (L u.1) u.2 r (c.indices t u) := by
  obtain ⟨p,rfl⟩ := c.surjective u
  erw [indices,profile,byEdge_apply,byEdge_apply]
  rfl

omit [Fintype E] [Fintype X] in
theorem pair_columns (hf : ∀ e, Frame (L e)) (t : Ends N D) (e : E) :
    c.profile (vectors (sides L N) t) (e,true) ⬝ᵥ c.profile (vectors (sides L N) t) (e,false) =
      delta (c.indices t (e,true)) (c.indices t (e,false)) := by
  rw [dotProduct_comm]
  simp only [dotProduct,c.at_side,sideMatrix,ite_true,Bool.false_eq_true,ite_false]
  change ((L e)ᴴ * L e) (c.indices t (e,false)) (c.indices t (e,true)) = _
  rw [(hf e).eq,one_apply,delta]
  simp only [eq_comm]

variable [∀ e, Fintype (D e)]

include c in
theorem compact (hf : ∀ e, Frame (L e)) (F : ∀ i, (∀ j, D ((N i).edge j)) → ℂ) :
    contraction R N (fun i => across (sides L N i) *ᵥ F i) =
      ∑ x : ∀ e, D e, ∏ i, F i (fun j => x ((N i).edge j)) := by
  rw [c.expand]
  symm
  refine Fintype.sum_of_injective (duplicate (D := D) N) ?_ _ _ ?_ ?_
  · intro x y he
    funext e
    rw [← c.indices_duplicate x (e,true),← c.indices_duplicate y (e,true),he]
  · intro t ht
    obtain ⟨e,he⟩ := not_forall.mp (fun h => ht ⟨_,c.duplicate_indices t h⟩)
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ e) ?_)
    rw [c.pair_columns L hf,delta,ite_eq_right he]
  · intro x
    simp only [bonds,c.pair_columns L hf,c.indices_duplicate,delta,ite_true,Finset.prod_const_one,
      mul_one]
    rfl

end Holant.Layout.Network.Closed
