import Holant.GraphMinimum
import Holant.WordPairing

/-!
# Simultaneous pairing of all local words in a residual network
-/

noncomputable section
namespace Holant.Layout.Network
open Classical Replica Residual

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k k' : Subfield ℂ} {Γ : Menu} {x y : Data R N}

abbrev Active (y : Data R N) (i : X) := {t : (N i).label.ι // row R N y i t ≠ 0}

abbrev words (y : Data R N) (i : X) : SectorWords (N i).I (Active y i) where
  S j := (R ((N i).edge j)).sectors.I
  mark t := (N i).sector t.val
  V j := (R ((N i).edge j)).sectors.V
  value t := row R N y i t.val
  active t := t.property

def Minimum.display (h : Minimum k k' Γ R N x y) (i : X) :
    (words y i).Display k' (atTarget R N y) where
  W := endpoint R N i
  w := boundary R N i
  E := frameAt R N i
  ctrl := h.slot i
  Z := (N i).label.ι
  z := alphabet R N i
  labels := Vertex.labels (P := vertices R N) y i
  v := full R N y i
  joint := joint y i
  word := Subtype.val
  entry _ := rfl

def Supported (y : Data R N) := ∀ i, (words y i).Supported

def Paired (y : Data R N) := ∀ i, ∃ S : (words y i).Frames, Nonempty (SectorWords.FixedPairs S)

theorem Minimum.tests (h : Minimum k k' Γ R N x y) (s : Supported y) (i : X) :
    (words y i).Tests := (h.display i).tests (s i)

theorem Minimum.paired (h : Minimum k k' Γ R N x y) (s : Supported y) : Paired y :=
  fun i => (h.display i).paired (s i)

theorem Family.pairing [IsAlgClosed k] [ConjField k] (h : Family k Γ R N x)
    (hg : Γ.over k) (hq : NoQ k Γ) :
    ∃ y, Minimum k ⊤ Γ R N x y ∧ (Supported y → Paired y) := by
  obtain ⟨y,r⟩ := h.minimum hg hq ⊤
  exact ⟨y,r,r.paired⟩

end Holant.Layout.Network
