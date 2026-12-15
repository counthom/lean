import Holant.WordDisplay

/-!
# The two tests at one endpoint

All partition tests, including their two-copy versions, use the same
display and only the collective support hypothesis.
-/

open Matrix
noncomputable section
namespace Holant.Residual.SectorWords.Display
open Classical Replica Layout

variable {I X : Type} [Fintype I] [DecidableEq I] {k : Subfield ℂ} {Γ : Menu}
    {F : SectorWords I X} (d : Display k Γ F)

def edge (p : End I) (t : d.Z) := linkState (d.v t) p.1 p.2

theorem site_eq (i : I) (j : Neighbour i) (r : F.S i) (x : F.At i r) :
    d.edge ⟨i,j⟩ (d.word x.val) =
      inFrames (d.E i r) (d.neighbours i x.val j) (siteState (F.rows i r x) j) := by
  change siteState (d.physical i _) _ = _
  rw [d.row_eq i r x]
  exact site_frame (fun l : Neighbour i => d.w l.val) _ _ _ (d.frame i x.val) _

theorem link_eq (p : End I) (r : F.S p.1) (s : F.S (other p).1) (x : F.AtBoth p r s) :
    d.edge p (d.word x.val) = inFrames (d.E p.1 r) (d.E (other p).1 s) (F.link p r s x) := by
  rcases x with ⟨x,rfl,rfl⟩
  exact d.site_eq p.1 p.2 _ ⟨x,rfl⟩

variable [Fintype X] (h : F.Supported)
include d h

theorem partitions (i : I) (r : F.S i) (x : F.At i r) : SlotTests (F.rows i r x) :=
  (d.full h i).partitions (d.frame i x.val) (d.row_eq i r x) (d.unit h i r x)

theorem family (p : End I) :
    PairFamily k Γ d.z (d.w p.1) (d.w (other p).1) (d.E p.1) (d.edge p) :=
  (d.full h p.1).link p.2

theorem sites (i : I) (r : F.S i) : FamilyTests (F.rows i r) where
  active := rows_active i r
  partitions := d.partitions h i r
  first := ⟨d.Z,inferInstance,_,d.trace h i r,d.member i r⟩
  second j := by
    refine ⟨d.Z × d.Z,inferInstance,_,
      (d.family h ⟨i,j⟩).cross_trace (d.ctrl i) r,fun x => ?_⟩
    exact PairFamily.member ((d.ctrl i).frame r) (d.frame i x.val j)
      (d.site_eq i j r x) (d.site_eq i j r x)

theorem opposite_unit (p : End I) (x : X) :
    IsUnit (jointCross (opposite (linkState (F.value x) p.1 p.2))
      (opposite (linkState (F.value x) p.1 p.2))) := by
  have ht : OrdinaryTest (linkState (F.value x) p.1 p.2) :=
    (d.partitions h p.1 _ ⟨x,rfl⟩).site (Finset.notMem_empty p.2)
  have ha : IsUnit (partialLeft (linkState (F.value x) p.1 p.2)) := by
    rw [linkState,siteState_partial]
    exact d.unit h p.1 _ ⟨x,rfl⟩
  obtain ⟨e⟩ := ht.block ha
  have hu := link_faithful (v := F.value x) p.1 p.2 (d.unit h p.2.val _ ⟨x,rfl⟩)
  conv => arg 1; rw [e.reverse.eqn]
  exact jointCross_unit_frames e.reverse.left e.reverse.right (e.other_full hu)
    (jointCross_pair_unit e.reverse.pair e.reverse.first e.reverse.second.ne_zero)

end Holant.Residual.SectorWords.Display
