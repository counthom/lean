import Holant.StrandCoordinates

/-! # A nested packing of the same physical slots -/

open Matrix
noncomputable section
namespace Holant.Layout.Strand
open Classical Replica Residual

variable {I : Type} {J : I → Type} {U V : ∀ i, J i → Type}
open Compression

variable [Fintype I] [∀ i, Fintype (J i)] {u : ∀ i j, Bundle (U i j)}

def nested (p : ∀ i, Packing (u i)) (q : Packing (fun i => (p i).slots)) :
    Packing (fun z : Σ i, J i => u z.1 z.2) where
  ι := q.ι
  slots := q.slots
  place := (collect U).trans ((Equiv.piCongrRight (fun i => (p i).place)).trans q.place)
  law f := by
    change Layout.marks q.slots (fun x => q.place (fun i => (p i).place (fun j => f x ⟨i,j⟩))) = _
    rw [q.law,Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun i _ => (p i).law (fun x j => f x ⟨i,j⟩)

variable [DecidableEq I] {D : I → Type} [∀ i, Fintype (D i)]
    {a : ∀ i, Bundle (D i)} {k : Subfield ℂ} {Γ : Menu}

theorem nested_apply {B : ∀ i, Matrix (block U i) (D i) ℂ} {v : (∀ i, D i) → ℂ}
    (m : ∀ i, ∃ p : Packing (u i),
      ConeMap k Γ p.slots (a i) ((B i).submatrix p.place.symm id))
    (h : ∀ s : Packing a, InCone k Γ s.slots (v ∘ s.place.symm)) :
    ∃ r : Packing (fun z : Σ i, J i => u z.1 z.2),
      InCone k Γ r.slots (((across B *ᵥ v) ∘ collect U) ∘ r.place.symm) := by
  choose p hp using m
  let M := fun i => (B i).submatrix (p i).place.symm id
  obtain ⟨q,hq⟩ := packed_apply (A := M) hp h
  refine ⟨nested p q,?_⟩
  apply hq.same
  intro b
  exact Finset.sum_congr rfl fun _ _ => rfl

end Holant.Layout.Strand
