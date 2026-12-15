import Holant.WordSites
import Holant.ResidualPairedFamily

/-!
# Local pairing from sector controls

The only support assumptions are on sums within a sector. In both
directions of an edge the independent choices of words use the original
two copies of the alphabet.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Residual.SectorWords.Display
open Classical Replica Layout

variable {I X : Type} [Fintype I] [DecidableEq I] {k : Subfield ℂ} {Γ : Menu}
    {F : SectorWords I X} (d : Display k Γ F)

def back (p : End I) (t : d.Z) := opposite (d.edge p t)

theorem back_eq (p : End I) (r : F.S p.1) (s : F.S (other p).1) (x : F.AtBoth p r s) :
    d.back p (d.word x.val) =
      inFrames (d.E (other p).1 s) (d.E p.1 r) (opposite (F.link p r s x)) := by
  rw [back,d.link_eq p r s x]
  exact opposite_frames _ _ _

variable [Fintype X] (h : F.Supported)
include d h

theorem reverse_trace (p : End I) (s : F.S (other p).1) :
    ReversedTrace (comparisons (d.E (other p).1) (d.back p) s) := by
  have : Nonempty d.Z := d.z.nonempty
  have e := copies_of_alphabet d.labels
  have c := d.ctrl (other p).1
  have hh := (d.family h p).cone.opposite_cone
  refine ControlTest.slices c.two (e.pair e) (hh.crossed c.stable e) ?_ s
  intro b
  obtain ⟨⟨x,hx⟩⟩ := h.exists_at (other p).1 b
  subst b
  have g : opposite (d.edge p (d.word x)) = inFrames (d.E (other p).1 (F.mark x (other p).1))
      (d.E p.1 (F.mark x p.1)) (opposite (linkState (F.value x) p.1 p.2)) :=
    d.back_eq p _ _ ⟨x,rfl,rfl⟩
  apply jointRanges_of_unit (Set.mem_range_self (d.word x,d.word x))
  dsimp only
  erw [g,jointCross_frames (c.frame _) ((d.ctrl p.1).frame _),
    ((c.frame _).kron (c.frame _)).restrict_extend]
  exact d.opposite_unit h p x

theorem mixed (p : End I) (r : F.S p.1) (s : F.S (other p).1) (x y : F.AtBoth p r s) :
    Crossed (F.link p r s x) (F.link p r s y) := by
  have f := (d.ctrl p.1).frame r
  have g := (d.ctrl (other p).1).frame s
  have a := d.link_eq p r s x
  have b := d.link_eq p r s y
  have c := d.back_eq p r s x
  have e := d.back_eq p r s y
  exact ⟨d.Z × d.Z,d.Z × d.Z,inferInstance,inferInstance,_,_,
    (d.family h p).cross_trace (d.ctrl p.1) r,d.reverse_trace h p s,
    PairFamily.member f g a a,PairFamily.member f g a b,
    PairFamily.member g f c c,PairFamily.member g f e e⟩

theorem tests : F.Tests := ⟨d.sites h,h,d.mixed h⟩

/-- All words of the displayed tensor factor simultaneously, in frames
depending only on a slot and its sector. -/
theorem paired : ∃ S : F.Frames, Nonempty (FixedPairs S) :=
  (d.tests h).paired_family

end Holant.Residual.SectorWords.Display
