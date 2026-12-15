import Holant.FaceLineLabels
import Holant.TwistPhysicalFormula

/-!
# Fullness after adding opposite strands, over the complex numbers

The two hypotheses on entries describe the actual open products:
resolve the measured positions on equal copies, or double them,
join the dummy ends and choose the two line labels independently.
The input tensor on those positions is common to both constructions.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Tower Measurement Measurement.Device
open Residual.Scaling.Words
variable {Γ : Menu} {k k' : Subfield ℂ} {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {v : J → J ⊕ J → ℤ}
    {M I U X Y : Type} [Fintype M] [DecidableEq M] [Fintype U] [DecidableEq U]
    [Fintype X] [Fintype Y] {q : I → Port}
    (g : ∀ j, Device k Γ (q j).wire v) (z : ∀ j, (g j).B) (t : M → I)
    {σ : Equiv.Perm M} (ht : ∀ i, t (σ i) = t i) {s : Finset M}
    {A B : M → Edge} {S : U → Edge} {r : Profile S}
    {F : X → Node (edges A S)} {x : Data (edges A S) F}

theorem Lines.survive (hs : Starts σ s) (d : Lines F r (rays g z t))
    (T : Bounds r → Closing.Open (ambient q t))
    (opposite : ∀ a b w, d.readout x a b w = independentRaw g z t ht (T w) a b)
    (l : Labels (Device.words g z t))
    (h : Robust (spread (J ⊕ J) r)
      (fun w => parallelRaw g z t (fun j => T (flatten _ r w j)) l)) :
    ∀ p : U × Bool, FullAt x (keep p) (r p) := by
  obtain ⟨c,e⟩ := simultaneous g z t ht hs l
  let L := d.expansion (Shift.byEdge (J ⊕ J) s) c
  apply L.full
  have b : L.build x = fun w => parallelRaw g z t (fun j => T (flatten _ r w j)) l := by
    funext w
    rw [Expansion.entry,e]
    refine Finset.sum_congr rfl fun y _ => congrArg (c y * ·) ?_
    exact Finset.prod_congr rfl fun j _ => opposite (y j) (Lines.shuffle _ y j) _
  rwa [b]

variable {N : Y → Node (edges B (copies (J ⊕ J) S))}
    {u w : Data (edges B (copies (J ⊕ J) S)) N}
    {τ : Choice N} {a : Profile B} {γ : Closed (edges B (copies (J ⊕ J) S)) N}

theorem opposite_full (hs : Starts σ s) (d : Lines F r (rays g z t))
    (T : Bounds r → Closing.Open (ambient q t))
    (opposite : ∀ a b w, d.readout x a b w = independentRaw g z t ht (T w) a b)
    (l : Labels (Device.words g z t))
    (thin : Thin B) (f : Fits τ (mixed a (spread (J ⊕ J) r)))
    (aligned : ∀ y, expose thin γ f u y = parallelRaw g z t (fun j => T (flatten _ r y j)) l)
    (m : Minimum k k' Γ _ N u w) (regular : Regular w) (live : γ.Admissible w τ) :
    ∀ p : U × Bool, FullAt x (keep p) (r p) := by
  apply Lines.survive g z t ht hs d T opposite l
  rw [← funext aligned]
  exact expose_robust thin f m regular live

end Holant.Layout.Network.Faces
