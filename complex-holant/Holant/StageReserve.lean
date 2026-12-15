import Holant.StageRoutes

/-! # Every retained occurrence is full or has only one-dimensional sectors -/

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

structure Placement (ns : List LineType) where
  sectors : ∀ i, Layout.Sectors (s.item ls D i).ι
  basis : ∀ i j, Bundle ((sectors i).V j)
  ready : ∀ i, Prepared k Γ (s.item ls D i) (sectors i) (basis i)
  allowed : ∀ i j, port (basis i j) ∈ qs ∨ port (basis i j) ∈ ns.map LineType.port
  good : ∀ i, D.Full i.val ∨ ∀ j, Fintype.card ((sectors i).V j) = 1

variable {s ls D}

theorem known (h : Diagram.Input k Γ ps ls D) (e : D.E) :
    D.W e ∈ ps ∨ D.W e ∈ ls.map LineType.port :=
  (h.types e).imp_left And.left

def Inventory.place (w : Inventory s ls ns) (h : Diagram.Input k Γ ps ls D) :
    Placement s ls D ns :=
  let r := fun i : s.Rest ls D => w.reserve (s.item ls D i) (known h i.val) i.property
  { sectors := fun i => (r i).choose
    basis := fun i => (r i).choose_spec.choose
    ready := fun i => (r i).choose_spec.choose_spec.1
    allowed := fun i => (r i).choose_spec.choose_spec.2.1
    good := fun i => (r i).choose_spec.choose_spec.2.2.imp_left fun m =>
      ((h.types i.val).resolve_right m).2 }

namespace Placement
variable (a : Placement s ls D ns)

abbrev wires (i : s.Rest ls D) : Edge := ⟨s.item ls D i,a.sectors i⟩

theorem next (w : Inventory s ls ns) :
    NextPorts (q := s.measuredAt) s.device (s.whichDevice ls D)
      (S := a.wires) a.basis qs ns :=
  ⟨a.ready,a.allowed,fun i => w.recorded (s.whichDevice ls D i)⟩

theorem safe :
    SafeInput (q := s.measuredAt) s.device (s.whichDevice ls D)
      (S := a.wires) (s.orderedState ls D) := by
  intro i j h
  let e := (D.G i).edge j
  change Tied.Grouped.retained (s.sortEdges ls D e) at h
  have r : ∃ t, s.sortEdges ls D e = Sum.inr t := by
    cases t : s.sortEdges ls D e with
    | inl z => rw [t] at h; exact h.elim
    | inr z => exact ⟨z,rfl⟩
  obtain ⟨u,t⟩ := r
  rcases a.good u with f|l
  · left
    have d : e = u.val := ((s.sortEdges ls D).eq_symm_apply.mpr t)
    apply s.ordered_return ls D i j
    exact (congrArg D.Full d).mpr f
  right
  change ∀ z, Fintype.card
    ((before (q := s.measuredAt) s.device (s.whichDevice ls D) a.wires
      (s.sortEdges ls D e)).sectors.V z) = 1
  rw [t]
  exact l

end Placement
end Schedule
end Holant.Tower
