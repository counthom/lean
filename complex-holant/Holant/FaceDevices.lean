import Holant.FaceCarrier

/-! # The two physical choices of line bases -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Compression Tower Measurement Measurement.Device
open Residual.Scaling.Words
variable {Γ : Menu} {k : Subfield ℂ} {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {v : J → J ⊕ J → ℤ}
    {M I : Type} {q : I → Port}
    (g : ∀ j, Device k Γ (q j).wire v) (z : ∀ j, (g j).B) (t : M → I)

abbrev packed := fun i => Tower.port ((g (t i)).u ⊙ₕ (g (t i)).u)
abbrev equalBank := bank (P := packed g t) (fun i => (g (t i)).supportCarrier)
abbrev otherBank := bank (P := doubled (portAt q t)) (fun i => (g (t i)).orientedCarrier)
abbrev equalOp := adapter (P := packed g t) (fun i => (g (t i)).supportCarrier)
abbrev otherOp := adapter (P := doubled (portAt q t)) (fun i => (g (t i)).orientedCarrier)

abbrev equalThin : Thin (equalBank g t) :=
  thin_bank (P := packed g t) (fun i => (g (t i)).supportCarrier)
abbrev otherThin : Thin (otherBank g t) :=
  thin_bank (P := doubled (portAt q t)) (fun i => (g (t i)).orientedCarrier)

def sameEnds (l : Labels (Device.words g z t)) : Profile (equalBank g t) :=
  fun i => ⟨z (t i.1),l i.1⟩

def otherName (i : M) (x : rays g z t i) : (otherBank g t i).sectors.I :=
  ⟨z (t i),x⟩

theorem same_gate (l : Labels (Device.words g z t)) (i : M) :
    gate (equalOp g t) (sameEnds g z t l) i =
      firstGates (p := portAt q t) (deviceAt g t) (sectorAt g z t) i (l i) := by
  rw [equalOp,gate_bank]
  exact (g (t i)).supportCarrier.through ⟨z (t i),l i⟩

theorem other_gate (x y : Labels (rays g z t)) (i : M) :
    gate (otherOp g t) (endsAt (otherName g z t) x y) i =
      crossing g z t i (x i) (y i) := by
  rw [otherOp,gate_bank]
  exact (g (t i)).oriented (z (t i)) (x i) (y i)

end Holant.Layout.Network.Faces
