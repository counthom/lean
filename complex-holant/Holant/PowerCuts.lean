import Holant.PowerCoordinates

/-! # The aligned measurement preserves fullness of every retained cut -/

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

variable (p : supportLabels d b S G) (m : valueLabels S y)

abbrev converted (d : Device k Γ P.wire v) (b : M → d.B) (D : Ops (physicalTypes S) Q)
    (x : State (Fusion.wires M P Q) G) :=
  push (oldOps (q := fun _ => P) (uniform d) b D) x

omit [DecidableEq X] [DecidableEq M] [DecidableEq U] in
theorem aligned_cuts (c : Compression.Closed G) (a : Usable k Γ D)
    (f : FullCuts (converted d b D x)) : OrdinaryCuts (powerNet u D p) := by
  obtain ⟨l⟩ := before_labels (q := fun _ => P) (uniform d) b a G
  exact grouped_cuts (q := fun _ => P) (uniform d) b D l p
    (copied_rows u c b) (fun i j _ => l.returns f i j)

theorem measured_nonzero [IsAlgClosed k] [ConjField k] (hg : Γ.over k) (hq : NoQ k Γ)
    (a : Usable k Γ D) (f : FullCuts (converted d b D x))
    (l : Sheets.Words d b)
    (nz : value (powerNet u D p) (assignment r p l) ≠ 0) :
    ∀ j : U × Bool, FullAt (pairNet y D m) (keep j) (r j) :=
  layers_nonzero u y D r p m hg hq a l (aligned_cuts u D p c a f) nz

end Holant.Layout.Network.Faces
