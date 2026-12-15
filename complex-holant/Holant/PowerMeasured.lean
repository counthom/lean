import Holant.PowerInput

/-!
# Fullness in both physical measurements, from the original full input

One occupied device may occur at any number of edges. Its incident
sectors can be prescribed separately at each edge. Every retained edge
already carries a residual test.
-/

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
    (r : Profile S)

variable (p : supportLabels d b S G) (m : valueLabels S y)

omit [DecidableEq X] [DecidableEq M] [DecidableEq U] in
theorem aligned_full (c : Compression.Closed G)
    (a : ∀ i, ResidualData k Γ (S i).port.wire (S i).sectors)
    (f : FullCuts x) : OrdinaryCuts (powerNet u (identityOps S) p) :=
  aligned_cuts u _ p c (identity_usable a)
    (identity_full (q := fun _ => P) (uniform d) b f)

theorem measured_full [IsAlgClosed k] [ConjField k] (hg : Γ.over k) (hq : NoQ k Γ)
    (a : ∀ i, ResidualData k Γ (S i).port.wire (S i).sectors)
    (f : FullCuts x) (l : Sheets.Words d b)
    (nz : value (powerNet u (identityOps S) p) (assignment r p l) ≠ 0) :
    ∀ j : U × Bool, FullAt (pairNet y (identityOps S) m) (keep j) (r j) :=
  layers_nonzero u y _ r p m hg hq (identity_usable a) l (aligned_full u p c a f) nz

end Holant.Layout.Network.Faces
