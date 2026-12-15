import Holant.OpenMarginal

/-!
# One vertex with the slots of all selected words

The labels and sectors are fixed. All edges keep their names and
become loops on this one vertex. Neither end is contracted yet.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Network
open Classical Replica Residual
variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k k' : Subfield ℂ} {Γ : Menu} {x y : Data R N} {t : Choice N} {c : Closed R N}

namespace Frozen
open OpenProduct Strand

abbrev oneNode (t : Choice N) (_ : Unit) : Node R where
  label := Tower.port Bundle.empty
  I := Incidence R N
  edge z := (N z.1).edge z.2
  sign z := (N z.1).sign z.2
  sector _ z := (N z.1).sector (t z.1) z.2

abbrev spine (t : Choice N) := piece R (oneNode t) () ()

def grouping (t : Choice N) : Packing (fun i => (piece R N i (t i)).slots) where
  ι := (spine t).ι
  slots := (spine t).slots
  place := ((Equiv.piCongrRight (fun i => (piece R N i (t i)).place.symm)).trans
    (collect (fun i => letter R N i (t i))).symm).trans (spine t).place
  law f := by
    let z := fun a i => (piece R N i (t i)).place.symm (f a i)
    refine ((spine t).law (fun a j => z a j.1 j.2)).trans ?_
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := (piece R N i (t i)).law (fun a => z a i)
    simp only [z,Equiv.apply_symm_apply] at h
    exact h.symm

def merge (t : Choice N) (x : Data R N) : Data R (oneNode t) :=
  fun _ => tensor (fun i => x ⟨i,t i⟩) ∘ (grouping t).place.symm

theorem merge_row (t : Choice N) (x : Data R N) :
    row R (oneNode t) (merge t x) () () =
      OpenProduct.joint (V := fun i => letter R N i (t i)) (fun i => row R N x i (t i)) := by
  funext z
  change tensor (fun i => x ⟨i,t i⟩) (fun i => (piece R N i (t i)).place
    (fun j => (spine t).place.symm ((spine t).place z) ⟨i,j⟩)) = _
  rw [Equiv.symm_apply_apply]
  rfl

omit [Fintype E] in
theorem one_closed (c : Closed R N) (t : Choice N) : Closed R (oneNode t) := by
  constructor
  · rintro ⟨⟨⟩,i⟩ ⟨⟨⟩,j⟩ e
    exact congrArg (fun z => Sigma.mk () z) (c.injective (a₁ := i) (a₂ := j) e)
  intro z
  obtain ⟨i,h⟩ := c.surjective z
  exact ⟨⟨(),i⟩,h⟩

end Frozen
end Holant.Layout.Network
