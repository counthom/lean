import Holant.InputValue

/-!
# Regular functions for changing all incidences at once

There is no denominator involving a vertex value. Each entry is
regular at the specified limit if both signed edge maps are.
-/

open Matrix
noncomputable section
namespace Holant

variable {T : Type*} {A B I D : Type} {p : T → I → ℂ} {t : T}

theorem FractionAt.prod [Fintype A] {v : T → A → ℂ} (h : ∀ i, FractionAt p t (fun w => v w i)) :
    FractionAt p t (fun w => ∏ i, v w i) := by
  classical
  generalize (Finset.univ : Finset A) = s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact (PolyFn.const _ _).fraction _
  | @insert i s hi ih => simp only [Finset.prod_insert hi]; exact (h i).mul ih

def FractionMatrix (p : T → I → ℂ) (t : T) (F : T → Matrix A B ℂ) :=
  ∀ i j, FractionAt p t (fun w => F w i j)

theorem PolyMatrix.fractions {L : T → Matrix A B ℂ} (h : PolyMatrix p L) (t : T) :
    FractionMatrix p t L := fun i j => (h i j).fraction t

theorem FractionMatrix.mul [Fintype B] {L : T → Matrix A B ℂ} {R : T → Matrix B D ℂ}
    (h : FractionMatrix p t L) (g : FractionMatrix p t R) :
    FractionMatrix p t (fun w => L w * R w) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact FractionAt.sum fun k => (h i k).mul (g k j)

namespace Layout.Compression
open Classical Replica Residual Network

variable {E X : Type} [Fintype E] [Fintype X] {W V : E → Tower.Port} {G : X → Ports E}

theorem regular_push {D : T → Ops V W} {u : T → State W G}
    (g : ∀ e s, FractionMatrix p t (fun w => D w e s))
    (h : ∀ i a, PolyFn p (fun w => u w i a)) :
    ∀ z, FractionAt p t (fun w => cells (push (D w) (u w)) z) := by
  rintro ⟨⟨i,s⟩,a⟩
  let b := (panelAt V G i).place.symm a
  change FractionAt p t (fun w => (across (atPorts (D w) G i) *ᵥ tensor (u w) i) b)
  simp only [mulVec,dotProduct,across,of_apply]
  refine FractionAt.sum fun z => FractionAt.mul (FractionAt.prod fun j => ?_) ?_
  · exact g _ _ _ _
  exact (h ⟨i,()⟩ ((panelAt W G i).place z)).fraction t

end Layout.Compression
end Holant
