import Holant.JointStep

/-! # The factors of a joint measurement are positive integers -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Compression Tower Measurement Measurement.Device
open Residual.Scaling.Words
variable {Γ : Menu} {k : Subfield ℂ} {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {v : J → J ⊕ J → ℤ}
    {M I : Type} {q : I → Port}
    (g : ∀ j, Device k Γ (q j).wire v) (t : M → I)

variable {U X : Type} [Fintype M] [DecidableEq M] [Fintype U] [DecidableEq U] [Fintype X] {S : U → Edge} 
    {G : X → Ports (M ⊕ U)} {x : State (oldInput q t (physicalTypes S)) G}
    {u : State (newInput g t (physicalTypes S)) (Sheets.portList (J ⊕ J) G)}
    {c : Compression.Closed G} 
variable [Fintype I] [DecidableEq I] [DecidableEq X]
    {m : ℕ} {ls : List LineType} {ps : List Port} {f : FramesAt S}
open Measurement.Closing

namespace Round
variable {g t} (r : Round g t c x f ps ls m) (i : r.Passed)

def amount := ∏ j : (r.pairs i.val.1).plan.starts, Fintype.card ((g (t j.val)).D (i.val.1 j.val))

theorem amount_cast : (r.amount i : ℂ) = r.divisor i := by
  rw [amount,Nat.cast_prod]
  rfl

theorem amount_pos : 0 < r.amount i := Finset.prod_pos fun _ _ => Fintype.card_pos

theorem edges : Fintype.card (r.child i).E ≤ 2 * Fintype.card (M ⊕ U) :=
  (r.children _ _ i.property).edges

end Round
end Holant.Layout.Network.Faces
