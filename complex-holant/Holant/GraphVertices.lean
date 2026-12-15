import Holant.PackedTransport

/-!
# Verifying simultaneous changes and moment equations on all slots
-/

open Matrix
noncomputable section
namespace Holant.Layout.Network
open Classical Replica Residual

variable {E X : Type} [Fintype E] [Fintype X] (R : E → Edge) (N : X → Node R)

abbrev endpoint (x : X) (i : (N x).I) := (R ((N x).edge i)).port.ι
abbrev letter (x : X) (t : (N x).label.ι) (i : (N x).I) :=
  (R ((N x).edge i)).sectors.V ((N x).sector t i)
abbrev boundary (x : X) (i : (N x).I) : Bundle (endpoint R N x i) :=
  (large R N ((N x).edge i)).side ((N x).sign i)
abbrev physical (x : X) (i : (N x).I) : Bundle (endpoint R N x i) :=
  (R ((N x).edge i)).port.wire.side ((N x).sign i)
abbrev word (x : X) (t : (N x).label.ι) (i : (N x).I) : Bundle (letter R N x t i) :=
  (small R ((N x).edge i) ((N x).sector t i)).side ((N x).sign i)

abbrev panel (x : X) := Packing.choose (boundary R N x)
abbrev piece (x : X) (t : (N x).label.ι) := Packing.choose (word R N x t)
abbrev frameAt (x : X) (i : (N x).I) :=
  fun t => (R ((N x).edge i)).sectors.target t ((N x).sign i)
abbrev target (x : X) (t : (N x).label.ι) (i : (N x).I) :=
  frameAt R N x i ((N x).sector t i)
abbrev source (x : X) (t : (N x).label.ι) (i : (N x).I) :=
  (R ((N x).edge i)).sectors.source ((N x).sector t i) ((N x).sign i)

def vertices (x : X) : Vertex where
  Z := (N x).label.ι
  label := alphabet R N x
  A := (panel R N x).ι
  actual := (panel R N x).slots
  B t := (piece R N x t).ι
  small t := (piece R N x t).slots
  L t := (panel R N x).lift (piece R N x t) (target R N x t)
  J t := (panel R N x).lift (piece R N x t) (source R N x t)

theorem fits : Vertex.Fits (vertices R N) (FitsEdges R N) := by
  intro g
  obtain ⟨f,h,e,r⟩ := rotate R N g
  refine ⟨f,h,e,fun x t => ?_⟩
  apply Packing.transport
  exact fun i => r ((N x).edge i) ((N x).sector t i) ((N x).sign i)

theorem reads : Vertex.Reads (vertices R N) := by
  intro M
  obtain ⟨T,h⟩ := tests R N M
  refine ⟨T,fun x t => ?_⟩
  apply Packing.cut
  · exact fun i => (R ((N x).edge i)).sectors.frame_target _ _
  exact fun i => (R ((N x).edge i)).sectors.compress_slot M T
    (a := large R N ((N x).edge i)) (B := small R ((N x).edge i))
    (h ((N x).edge i)) ((N x).sector t i) ((N x).sign i)

abbrev Data := Vertex.Data (vertices R N)
abbrev row (y : Data R N) (x : X) (t : (N x).label.ι) : (∀ i, letter R N x t i) → ℂ :=
  y ⟨x,t⟩ ∘ (piece R N x t).place

def full (y : Data R N) (x : X) (t : (N x).label.ι) :=
  across (target R N x t) *ᵥ row R N y x t

def original (y : Data R N) (x : X) (t : (N x).label.ι) :=
  across (source R N x t) *ᵥ row R N y x t

theorem packed_eq (y : Data R N) (x : X) (t : (N x).label.ι) :
    Vertex.packed (vertices R N) y x t = full R N y x t ∘ (panel R N x).place.symm :=
  (panel R N x).act (piece R N x t) (target R N x t) _

theorem physical_eq (y : Data R N) (x : X) (t : (N x).label.ι) :
    Vertex.physical (vertices R N) y x t = original R N y x t ∘ (panel R N x).place.symm :=
  (panel R N x).act (piece R N x t) (source R N x t) _

end Holant.Layout.Network
