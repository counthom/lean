import Holant.BankSector

/-! # The prescribed whole-sector adapters on both sides of each measured edge -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Compression Tower Measurement Measurement.Device
open Residual.Scaling.Words
variable {Γ : Menu} {k : Subfield ℂ} {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {v : J → J ⊕ J → ℤ}
    {M I : Type} {q : I → Port}
    (g : ∀ j, Device k Γ (q j).wire v) (z : ∀ j, (g j).B) (t : M → I)

def pairOp : Ops (physicalTypes (otherBank g t)) (doubled (portAt q t)) :=
  both (W := doubled (portAt q t)) (V := physicalTypes (otherBank g t))
    (fun i => (g (t i)).selectPair (z (t i)) * (g (t i)).orientedCarrier.E)
    (fun i => (g (t i)).orientedCarrier.R * (g (t i)).selectPair (z (t i)))

theorem pairOp_access (hg : Γ.over k) : Usable k Γ (pairOp g z t) := by
  refine ⟨fun i => (g (t i)).orientedCarrier.residual,?_⟩
  intro i s
  have a := (g (t i)).pair_wire (z (t i)) hg
  cases s
  · exact (coneMap_of_has (a.mul (g (t i)).orientedCarrier.put)).transpose
  exact coneMap_of_has ((g (t i)).orientedCarrier.read.mul a)

theorem pairOp_bond (i : M) :
    (pairOp g z t i false)ᵀ * pairOp g z t i true = (g (t i)).selectPair (z (t i)) := by
  let d := g (t i)
  let a := z (t i)
  change (d.selectPair a * d.orientedCarrier.E)ᵀᵀ * (d.orientedCarrier.R * d.selectPair a) = _
  rw [transpose_transpose,← Matrix.mul_assoc]
  exact d.pair_held a

theorem pairOp_gate (x y : Labels (rays g z t)) (i : M) :
    gate (pairOp g z t) (endsAt (otherName g z t) x y) i =
      crossing g z t i (x i) (y i) := by
  let d := g (t i)
  let a := z (t i)
  refine Eq.trans ?_ (d.pair_gate a (x i) (y i))
  ext c r
  rw [gate,of_apply,Matrix.mul_apply,Fintype.sum_unique]
  change ((d.orientedCarrier.c.E ⟨a,x i⟩)ᵀ * (d.selectPair a * d.orientedCarrier.E)ᵀ)
      (Classical.arbitrary (Fin 1)) c *
    (d.orientedCarrier.c.R ⟨a,y i⟩ * (d.orientedCarrier.R * d.selectPair a))
      (Classical.arbitrary (Fin 1)) r = _
  rw [← transpose_mul, Subsingleton.elim (Classical.arbitrary (Fin 1)) default]
  rfl

end Holant.Layout.Network.Faces
