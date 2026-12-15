import Holant.CarrierMixed
import Holant.FaceActual

/-! # Entry of a pair of line coordinates through the physical converters -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Compression Tower Measurement
variable {Γ : Menu} {k : Subfield ℂ} {M : Type} {P : M → Port} {I : M → Type}
    [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    {L : ∀ i, I i → Sq (P i).ι} (d : ∀ i, Carrier k Γ (P i).wire (L i))

abbrev bank : M → Edge := fun i => (d i).edge

theorem thin_bank : Thin (bank d) := fun _ _ => inferInstanceAs (Subsingleton (Fin 1))

def adapter : Ops (physicalTypes (bank d)) P :=
  both (W := P) (V := physicalTypes (bank d)) (fun i => (d i).E) (fun i => (d i).R)

theorem gate_bank (s : Profile (bank d)) (i : M) :
    gate (adapter d) s i =
      ((d i).E * (d i).c.E (s (i,false))) * ((d i).c.R (s (i,true)) * (d i).R) := by
  ext a b
  rw [gate,of_apply,Matrix.mul_apply,Fintype.sum_unique]
  change (((d i).c.E (s (i,false)))ᵀ * (d i).Eᵀ) (Classical.arbitrary (Fin 1)) a *
    ((d i).c.R (s (i,true)) * (d i).R) (Classical.arbitrary (Fin 1)) b = _
  rw [← transpose_mul, Subsingleton.elim (Classical.arbitrary (Fin 1)) default]
  rfl

end Holant.Layout.Network.Faces
