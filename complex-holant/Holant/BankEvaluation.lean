import Holant.BankValue

/-! # The single physical value graph for a prescribed sector tuple -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Compression Tower Measurement Measurement.Device
open Residual.Scaling.Words
variable {Γ : Menu} {k : Subfield ℂ} {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {v : J → J ⊕ J → ℤ}
    {M I : Type} {q : I → Port}
    (g : ∀ j, Device k Γ (q j).wire v) (z : ∀ j, (g j).B) (t : M → I)
variable {U X Y Z : Type} [Fintype M] [DecidableEq M] [Fintype U] [DecidableEq U]
    [Fintype X] [Fintype Y] [Fintype Z] {S : U → Edge} {Q : U → Port}
    {G : X → Ports (M ⊕ U)} {H : Y → Ports (M ⊕ U)}
    {N : Z → Ports (M ⊕ (J ⊕ J) × U)}
    {x : State (ports (portAt q t) Q) G}
    {y : State (ports (doubled (portAt q t)) Q) H}
    {u : State (ports (packed g t) (layers (J ⊕ J) Q)) N}
    (D : Ops (physicalTypes S) Q) (b : Sections S)
    {σ : Equiv.Perm M} (ht : ∀ i, t (σ i) = t i) {s : Finset M}
    (p : LabelsFor k Γ (edges (equalBank g t) (copies (J ⊕ J) S)) N)
    (a : Compression.Closed N)
    (w : Frames b) (m : LabelsFor k Γ (edges (otherBank g t) (pinned b w)) H) (c : Compression.Closed H)
open Measurement.Closing
variable (n : LabelsFor k Γ (before g t S) G) (f : Compression.Closed G)

abbrev narrow (y : State (ports (doubled (portAt q t)) Q) H) :=
  push (ops (pairOp g z t) (pickOps b w D)) y

theorem pair_contraction (T : Open (ambient q t)) :
    (∑ l, matched (p := portAt q t) (deviceAt g t) (sectorAt g z t) T σ
      (sizes σ (Device.physical q) t ht) l l) =
    close (auxiliary T (dummy (ambient q t) σ (sizes σ (Device.physical q) t ht)))
      (fun i => (g (t i)).selectPair (z (t i))) := by
  let B := auxiliary T (dummy (ambient q t) σ (sizes σ (Device.physical q) t ht))
  let P := secondGates (p := portAt q t) (deviceAt g t) (sectorAt g z t)
  refine Eq.trans ?_ ((close_sum B P).trans ?_)
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [← independent_same g z t ht,independentRaw]
    exact congrArg (close _) (funext fun i => crossing_same g z t i (l i))
  exact congrArg (close _) (funext fun i => (g (t i)).pair_sum (z (t i)))

include c f in
theorem narrow_value (hs : Starts σ s)
    (h : pairedEntry (dummy (ambient q t) σ (sizes σ (Device.physical q) t ht)) x y) :
    oldValue g z t D b n x =
      closedValue (narrow g z t D b w y) / dimensions (fun i => SectorAt g z (t i)) s := by
  rw [narrow,close_selected b w D c,paired_selected D b h,source_value g z t D b n f]
  erw [funext (pairOp_bond g z t)]
  refine Eq.trans (Device.ordinary σ g z t ht (selected D b x) hs) ?_
  rw [pair_contraction g z t ht]

end Holant.Layout.Network.Faces
