import Holant.PowerIdentity

/-! # Extending a test of one copied vertex to all signed ends -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Compression Tower Measurement Measurement.Device
open Residual.Scaling.Words
variable {Γ : Menu} {k : Subfield ℂ} {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {v : J → J ⊕ J → ℤ}
    {M U X : Type} [Fintype M] [DecidableEq M] [Fintype U] [DecidableEq U]
    [Fintype X] [DecidableEq X] {P : Port} {Q : U → Port} {S : U → Edge}
    {G : X → Ports (M ⊕ U)} {d : Device k Γ P.wire v} {ps : List Port} {n : ℕ}
    {x : State (Fusion.wires M P Q) G} {h : 1 < P.size} {c : Compression.Closed G}
    {b : M → d.B} (u : Sheets.Copies d ps h x) (y : Fusion.Layer d ps b c x n)
    (D : Ops (physicalTypes S) Q) (r : Profile S)

open Compression.Sheets
abbrev perLabel (d : Device k Γ P.wire v) (b : M → d.B) (Q : U → Port) :=
  newInput (q := fun _ => P) (uniform d) b Q

def copiedEnds (d : Device k Γ P.wire v) (b : M → d.B)
    (w : J ⊕ J → Ends (Fusion.wires M P Q)) : Ends (perLabel d b Q)
  | (.inl i,s) => (doubles d.e).symm fun k => w k (.inl i,s)
  | (.inr (k,j),s) => w k (.inr j,s)

omit [Fintype M] [DecidableEq M] [Fintype U] [DecidableEq U] in
theorem recoverEnds (d : Device k Γ P.wire v) (b : M → d.B) (h : 1 < P.size)
    (w : J ⊕ J → Ends (Fusion.wires M P Q)) (j : J ⊕ J) :
    (togetherPort d h).sheet (q := Q) (copiedEnds d b w) j = w j := by
  funext z
  obtain ⟨i,s⟩ := z
  cases i with
  | inl i => exact congrFun ((doubles d.e).apply_symm_apply (fun k => w k (.inl i,s))) j
  | inr i => rfl

omit [Fintype M] [DecidableEq M] [Fintype U] [DecidableEq U] in
theorem coordinate (d : Device k Γ P.wire v) (b : M → d.B)
    (w : J ⊕ J → Ends (Fusion.wires M P Q)) (e : M ⊕ U) (s : Bool)
    (j : CopiesAt (J ⊕ J) e) :
    copiedEnds d b w (Sheets.edge e j,s) =
      groupedInput (q := fun _ => P) (uniform d) b Q e (fun k => w k (e,s)) j := by
  cases e <;> rfl

omit [Fintype X] [DecidableEq X] [Fintype M] [DecidableEq M] [Fintype U] [DecidableEq U] in
theorem restriction (d : Device k Γ P.wire v) (b : M → d.B)
    (w : J ⊕ J → Ends (Fusion.wires M P Q)) (i : X) :
    restrictEnds (portList (J ⊕ J) G) (copiedEnds d b w) i =
      coords (q := fun _ => P) (uniform d) b Q G i (fun k => restrictEnds G (w k) i) :=
  funext fun a => coordinate d b w ((G i).edge a.1) ((G i).sign a.1) a.2

omit [DecidableEq X] [DecidableEq M] [DecidableEq U] in
theorem copied_rows (c : Compression.Closed G) (b : M → d.B) :
    CopiedRows (q := fun _ => P) (uniform d) b x u.state := by
  intro i f
  let z : J ⊕ J → Compression.Config (Fusion.wires M P Q) G := fun k =>
    Function.update (Classical.arbitrary (Compression.Config (Fusion.wires M P Q) G)) i (f k)
  let w := fun k => coordsAt c (z k)
  have e (k) : restrictEnds G (w k) i = f k := by
    unfold w z
    rw [restrict_coords,Function.update_self]
  have r := u.copied i (copiedEnds d b w)
  simp only [recoverEnds d b h w,e] at r
  have a := restriction (G := G) d b w i
  simp only [e] at a
  exact (congrArg (tensor u.state i) a.symm).trans r

end Holant.Layout.Network.Faces
