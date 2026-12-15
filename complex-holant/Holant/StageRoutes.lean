import Holant.StageInventory

/-! # Renumbering an arbitrary input for one simultaneous measurement -/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement Layout Reversed
variable {Γ Δ Ω : Menu} {k : Subfield ℂ} {p q : Port} {ls ms : List LineType}
variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {v : J → J ⊕ J → ℤ}
    {ps rs qs : List Port} {b : ℕ} (s : Schedule k Γ v ps rs qs b)
namespace Schedule
open Network.Faces
variable {ns : List LineType}
variable (ls : List LineType) {X : Type} [Fintype X] (D : Diagram X)
open Compression

abbrev Hits := {e : D.E // SelectedAt s ls (D.W e)}
abbrev Rest := {e : D.E // ¬ SelectedAt s ls (D.W e)}

def sortEdges : D.E ≃ s.Hits ls D ⊕ s.Rest ls D :=
  (Equiv.sumCompl (fun e => SelectedAt s ls (D.W e))).symm

def whichDevice (i : s.Hits ls D) : s.Types := i.property.2.2.choose

theorem device_eq (i : s.Hits ls D) : D.W i.val = s.measuredAt (s.whichDevice ls D i) :=
  i.property.2.2.choose_spec.1

theorem device_wide (i : s.Hits ls D) : 1 < (s.measuredAt (s.whichDevice ls D i)).size :=
  i.property.2.2.choose_spec.2

abbrev item (i : s.Rest ls D) := D.W i.val
abbrev ordered := oldInput s.measuredAt (s.whichDevice ls D) (s.item ls D)
abbrev slots := Compression.reindex (s.sortEdges ls D) D.G

theorem ordered_eq : D.W = s.ordered ls D ∘ s.sortEdges ls D := by
  funext e
  obtain ⟨i,rfl⟩ := (s.sortEdges ls D).symm.surjective e
  rw [Function.comp_apply,Equiv.apply_symm_apply]
  cases i with
  | inl i => exact s.device_eq ls D i
  | inr i => rfl

theorem slots_closed : Compression.Closed (s.slots ls D) :=
  D.closed.reindex (s.sortEdges ls D)

def orderedState : State (s.ordered ls D) (s.slots ls D) :=
  renameState (W := D.W) (G := D.G) (U := s.ordered ls D)
    (s.sortEdges ls D) (s.ordered_eq ls D) D.state

theorem ordered_value : closedValue (s.orderedState ls D) = D.scalar :=
  rename_value (W := D.W) (G := D.G) (U := s.ordered ls D)
    (s.sortEdges ls D) (s.ordered_eq ls D) D.state

theorem ordered_available (h : Diagram.Input k Γ ps ls D) : Compression.Available k Γ (s.orderedState ls D) :=
  Compression.Available.renameState (W := D.W) (G := D.G) (U := s.ordered ls D)
    (s.sortEdges ls D) (s.ordered_eq ls D) h.available

theorem ordered_return (i : X) (j : (D.G i).I) (h : D.Full ((D.G i).edge j)) :
    Network.Returns (s.orderedState ls D) i j () :=
  rename_return (W := D.W) (G := D.G) (U := s.ordered ls D)
    (s.sortEdges ls D) (s.ordered_eq ls D) D.state i j (h i j rfl)

end Schedule
end Holant.Tower
