import Holant.ChosenLifts

/-! # The inserted gates for matching outcomes on both ends -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Compression Tower Measurement Measurement.Device
open Residual.Scaling.Words
variable {Γ : Menu} {k : Subfield ℂ} {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {v : J → J ⊕ J → ℤ}
    {M I : Type} {q : I → Port}
    (g : ∀ j, Device k Γ (q j).wire v) (z : ∀ j, (g j).B) (t : M → I)
open Measurement.Closing

def sameWords (l : Labels (Device.words g z t)) : Sections (equalBank g t) :=
  fun i => ⟨z (t i),l i⟩

def sameRays (l : Labels (rays g z t)) : Sections (otherBank g t) :=
  fun i => otherName g z t i (l i)

theorem word_gate (l : Labels (Device.words g z t)) (i : M) :
    gates (equalOp g t) (sameWords g z t l) i =
      firstGates (p := portAt q t) (deviceAt g t) (sectorAt g z t) i (l i) := by
  let d := (g (t i)).supportCarrier
  change d.Eᵀᵀ * d.Q ⟨z (t i),l i⟩ * d.R = _
  rw [transpose_transpose,d.recover]
  rfl

theorem ray_gate (l : Labels (rays g z t)) (i : M) :
    gates (otherOp g t) (sameRays g z t l) i =
      crossing g z t i (l i) (l i) := by
  let d := (g (t i)).orientedCarrier
  change d.Eᵀᵀ * d.Q ⟨z (t i),l i⟩ * d.R = _
  rw [transpose_transpose,d.recover,crossing_same]
  rfl


theorem original_gate (i : M) :
    gates (R := fun j => oldEdge (P := q (t j)) (g (t j))) (W := portAt q t)
      (fun _ _ => 1) (fun j => z (t j)) i = (g (t i)).S.into (z (t i)) 1 := by
  rw [gates,transpose_one,Matrix.one_mul,Matrix.mul_one]

end Holant.Layout.Network.Faces
