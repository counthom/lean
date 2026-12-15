import Holant.FaceSurvive
import Holant.GraphBothBranches

/-! # Survival on the actual copy and opposite layers of a measured step -/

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

abbrev uniform (d : Device k Γ P.wire v) : ∀ _ : d.B, Device k Γ P.wire v := fun _ => d

abbrev supportLabels (d : Device k Γ P.wire v) (b : M → d.B)
    (S : U → Edge) (G : X → Ports (M ⊕ U)) :=
  LabelsFor k Γ (edges (equalBank (q := fun _ => P) (uniform d) b) (copies (J ⊕ J) S))
    (Sheets.portList (J ⊕ J) G)

abbrev valueLabels (S : U → Edge) (y : Fusion.Layer d ps b c x n) :=
  LabelsFor k Γ (edges (otherBank (q := fun _ => P) (uniform d) b) S)
    (collectPorts G y.arrangement.group)
variable (p : supportLabels d b S G) (m : valueLabels S y)

abbrev powerNet := alignedData (q := fun _ => P) (uniform d) b D p u.state
abbrev pairNet := oppositeData (q := fun _ => P) (uniform d) b D m y.state
abbrev assignment (l : Sheets.Words d b) :=
  label p (equalProfile (q := fun _ => P) (uniform d) id b r l)

theorem layers_nonzero [IsAlgClosed k] [ConjField k] (hg : Γ.over k) (hq : NoQ k Γ)
    (access : Usable k Γ D) (l : Sheets.Words d b)
    (cuts : OrdinaryCuts (powerNet u D p))
    (nz : value (powerNet u D p) (assignment r p l) ≠ 0) :
    ∀ j : U × Bool, FullAt (pairNet y D m) (keep j) (r j) :=
  physical_nonzero (q := fun _ => P) (uniform d) id b D r y.arrangement.same
    p (Sheets.closed (J ⊕ J) c) m (c.collect y.arrangement.group)
    hg hq y.arrangement.cycles (copied_actual _ u.copied) (batch_actual y.constructed)
    access u.available l cuts nz

end Holant.Layout.Network.Faces
