import Holant.RecordChild

/-! # A whole sector assignment becomes a single unlabelled physical child -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Compression Tower Measurement Measurement.Device
open Residual.Scaling.Words
variable {Γ : Menu} {k : Subfield ℂ} {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {v : J → J ⊕ J → ℤ}
    {M U X : Type} [Fintype M] [DecidableEq M] [Fintype U] [DecidableEq U]
    [Fintype X] [DecidableEq X] {P : Port} {S : U → Edge}
    {G : X → Ports (M ⊕ U)} {d : Device k Γ P.wire v} {ps : List Port} {n : ℕ}
    {x : State (Fusion.wires M P (physicalTypes S)) G} {h : 1 < P.size} {c : Compression.Closed G}
    {b : M → d.B} (u : Sheets.Copies d ps h x) (y : Fusion.Layer d ps b c x n)
    (r : Sections S)

variable (p : supportLabels d b S G) (m : valueLabels S y)
    (o : LabelsFor k Γ (before (q := fun _ => P) (uniform d) b S) G)
variable (a : FramesAt S) {qs : List Port} {ls : List LineType}

abbrev valueChild :=
  narrowGraph (q := fun _ => P) (uniform d) id b (identityOps S) r
    (fun i => a i (r i)) (c.collect y.arrangement.group) y.state

include u p in
theorem physical_child [IsAlgClosed k] [ConjField k] (hg : Γ.over k) (hq : NoQ k Γ)
    (ready : ∀ i, Prepared k Γ (S i).port (S i).sectors (a i))
    (ports : ∀ i j, Tower.port (a i j) ∈ qs ∨ Tower.port (a i j) ∈ ls.map LineType.port)
    (l : Recorder.lines d.orientedCarrier ⊆ ls) (f : FullCuts x)
    (nz : sectorValue d b r o x ≠ 0) :
    ∃ B : Diagram X, Diagram.Input k Γ qs ls B ∧
      sectorValue d b r o x = B.scalar / y.arrangement.factor ∧
      Diagram.Growth 2 (valueChild y r a) B := by
  have e := fun i => (ready i).residual
  have v := identity_usable e
  obtain ⟨B,hgph,val,growth,_⟩ := recorded_child (q := fun _ => P) (uniform d) id b (identityOps S) r y.arrangement.same
    p (Sheets.closed _ c) (fun i => a i (r i)) (c.collect y.arrangement.group)
    o c hg hq y.arrangement.cycles (copied_actual _ u.copied) (batch_actual y.constructed)
    v u.available (aligned_full u p c e f) (pickable r _ a ready v) y.available
    (fun i => ports i _) (fun _ => (Recorder.recorded d.orientedCarrier hg).keep l) nz
  exact ⟨B,hgph,val,growth⟩

end Holant.Layout.Network.Faces
