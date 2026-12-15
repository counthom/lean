import Holant.SlotWeights
import Holant.GraphPairing

/-!
# Opposite incidences use exactly the same sectors at a minimum

The scalar moment of one tagged sector counts its positive occurrences
with the word masses and subtracts the corresponding negative masses.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Network
open Classical Replica Residual

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k k' : Subfield ℂ} {Γ : Menu} {x y : Data R N}

abbrev visit (N : X → Node R) (i : X) (t : (N i).label.ι) (j : (N i).I) : Piece R :=
  ⟨(N i).edge j,(N i).sector t j⟩

def Seen (y : Data R N) (p : Piece R) (b : Bool) :=
  ∃ (i : X) (t : Active y i) (j : (N i).I), visit N i t.val j = p ∧ (N i).sign j = b

def tally (p : Piece R) (b : Bool) (N : X → Node R) (i : X) (t : (N i).label.ι)
    (j : (N i).I) : ℝ :=
  if visit N i t j = p then (if (N i).sign j = b then 1 else -1) else 0

def contribution (y : Data R N) (p : Piece R) (b : Bool) (z : Vertex.Keys (vertices R N)) :=
  (∑ j, tally p b N z.1 z.2 j) * wordMass (y z)

theorem Minimum.tally_zero (h : Minimum k k' Γ R N x y) (p : Piece R) (b : Bool) :
    ∑ z, contribution y p b z = 0 := by
  let w (a : Piece R) : ℂ := if a = p then (if b then 1 else -1) else 0
  obtain ⟨M,hm⟩ := assign_test (W := localType R) (fun a => w a • 1)
  have he (i : X) (t : (N i).label.ι) (j : (N i).I) :
      localSum M (word R N i t j) = (tally p b N i t j : ℂ) • 1 := by
    change localSum M ((fresh (localType R) (visit N i t j)).side ((N i).sign j)) = _
    cases b <;> cases hj : (N i).sign j <;> by_cases ht : visit N i t j = p <;>
      simp [Bundle.side,dual_local,hm,tally,hj,w,ht]
  obtain ⟨_,u⟩ := h.transport
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_zero,← u.separate M]
  exact Finset.sum_congr rfl fun z _ =>
    ((piece R N z.1 z.2).count_mass M _ (he z.1 z.2) (y z)).symm

theorem row_active (y : Data R N) (i : X) (t : (N i).label.ι) :
    row R N y i t ≠ 0 ↔ y ⟨i,t⟩ ≠ 0 := by
  apply not_congr
  constructor
  · intro h
    funext a
    obtain ⟨v,rfl⟩ := (piece R N i t).place.surjective a
    exact congrFun h v
  intro h
  funext v
  exact congrFun h _

theorem Minimum.opposite (h : Minimum k k' Γ R N x y) {p : Piece R} {b : Bool}
    (m : Seen y p b) : Seen y p (!b) := by
  by_contra hn
  have pos (i : X) (t : Active y i) (j : (N i).I) : 0 ≤ tally p b N i t.val j := by
    by_cases g : visit N i t.val j = p
    · have he : (N i).sign j = b := by
        by_contra he
        exact hn ⟨i,t,j,g,by cases b <;> simp_all⟩
      simp [tally,g,he]
    simp [tally,g]
  have np (z : Vertex.Keys (vertices R N)) : 0 ≤ contribution y p b z := by
    by_cases e : y z = 0
    · simp [contribution,e,wordMass]
    let t : Active y z.1 := ⟨z.2,(row_active y z.1 z.2).mpr e⟩
    exact mul_nonneg (Finset.sum_nonneg fun j _ => pos z.1 t j) (wordMass_pos e).le
  obtain ⟨i,t,j,f,g⟩ := m
  have hp : 0 < contribution y p b ⟨i,t.val⟩ := by
    refine mul_pos (Finset.sum_pos' (fun l _ => pos i t l) ⟨j,Finset.mem_univ _,?_⟩)
      (wordMass_pos ((row_active y i t.val).mp t.property))
    simp [tally,f,g]
  exact (Finset.sum_pos' (fun z _ => np z) ⟨_,Finset.mem_univ _,hp⟩).ne' (h.tally_zero p b)

end Holant.Layout.Network
