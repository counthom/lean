import Holant.StrandPorts
import Holant.StrandPacking

/-! # Physical converters for the simultaneous strand expansion -/

open Matrix
noncomputable section
namespace Holant.Layout.Strand
open Classical Replica Residual Reversed Tower Network

variable {E X : Type} {W : E → Port}
open Compression

variable (d : ∀ e, System (W e)) (G : X → Ports E)

variable {k : Subfield ℂ} {Γ : Menu} {p : Port}

namespace System

variable (T : System p)

def component (b : Bool) (s : T.S) : Matrix (cabling T) p.ι ℂ :=
  across (fun j => (T.localCuts j).sectors.source s b) * sectorRead T.whole.sectors s b

def converter (b : Bool) := ∑ s, T.component b s

abbrev outputs (b : Bool) (j : T.K) := (T.part j).wire.side b

structure Legal (k : Subfield ℂ) (Γ : Menu) : Prop where
  shows : Shown k Γ p.wire T.whole.P
  sides : ∀ b, ∃ a : Packing (T.outputs b),
    ConeMap k Γ a.slots (p.wire.side b) ((T.converter b).submatrix a.place.symm id)
  bond : (T.converter true)ᵀ * T.converter false = 1

end System

abbrev operation : Ops (cableType d) W := fun e => (d e).converter

variable [Fintype E] [Fintype X]

def expand (x : State W G) := flatten d G (push (operation d) x)

theorem expand_value (l : ∀ e, (d e).Legal k Γ) (c : Compression.Closed G) (x : State W G) :
    closedValue (expand d G x) = closedValue x :=
  (flatten_value d G _).trans (push_isometry c _ x (fun e => (l e).bond))

theorem expand_available (l : ∀ e, (d e).Legal k Γ) {x : State W G} (h : Available k Γ x) :
    Available k Γ (expand d G x) := by
  intro i
  rw [expand,flatten,tensor_pack,tensor_push]
  exact nested_apply (U := fibers d G i) (B := atPorts (operation d) G i)
    (u := fun j => (d ((G i).edge j)).outputs ((G i).sign j))
    (fun j => (l _).sides _) (h.in_pack i)

end Holant.Layout.Strand
