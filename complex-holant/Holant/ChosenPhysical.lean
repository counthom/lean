import Holant.ChosenBranches

/-! # Exact measurement identities and retained cuts for one physical layer -/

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

abbrev sectorValue (d : Device k Γ P.wire v) (b : M → d.B) (r : Sections S)
    (o : LabelsFor k Γ (before (q := fun _ => P) (uniform d) b S) G)
    (x : State (Fusion.wires M P (physicalTypes S)) G) :=
  oldValue (q := fun _ => P) (uniform d) id b (identityOps S) r o x

abbrev supportPoint (l : Sheets.Words d b) :=
  value (powerNet u (identityOps S) p) (assignment (sameProfile r) p l)

abbrev oppositePoint (l : Fusion.Rays d b) :=
  value (pairNet y (identityOps S) m)
    (pairedChoice (q := fun _ => P) (uniform d) id b r m l)

omit [DecidableEq X] in
theorem support_power (c : Compression.Closed G) :
    (∑ l, supportPoint u r p l) = sectorValue d b r o x ^ Fintype.card (J ⊕ J) :=
  support_sum (q := fun _ => P) (uniform d) id b (identityOps S) r p
    (Sheets.closed _ c) o c (copied_actual _ u.copied)

theorem opposite_division :
    sectorValue d b r o x = (∑ l, oppositePoint y r m l) / y.arrangement.factor :=
  opposite_sum (q := fun _ => P) (uniform d) id b (identityOps S) r
    y.arrangement.same m (c.collect _) o c y.arrangement.cycles (batch_actual y.constructed)

include u p in
theorem full_on_support [IsAlgClosed k] [ConjField k] (hg : Γ.over k) (hq : NoQ k Γ)
    (a : ∀ i, ResidualData k Γ (S i).port.wire (S i).sectors) (f : FullCuts x)
    (nz : sectorValue d b r o x ≠ 0) :
    ∀ j : U × Bool, FullAt (pairNet y (identityOps S) m) (keep j) (r j.1) := by
  obtain ⟨l,h⟩ := support_witness (q := fun _ => P) (uniform d) id b (identityOps S) r p
    (Sheets.closed _ c) o c (copied_actual _ u.copied) nz
  exact measured_full u y (sameProfile r) p m hg hq a f l h

end Holant.Layout.Network.Faces
