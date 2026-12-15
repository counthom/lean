import Holant.PhaseSurvival

/-! # The survival step using the residual support calculation -/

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
variable {N : Y → Node (edges B (copies (J ⊕ J) S))}
    {u w : Data (edges B (copies (J ⊕ J) S)) N}
    {τ : Choice N} {a : Profile B} {γ : Closed (edges B (copies (J ⊕ J) S)) N}

theorem opposite_nonzero [IsAlgClosed k] [ConjField k] (hg : Γ.over k) (hq : NoQ k Γ)
    (hs : Starts σ s) (d : Lines F r (rays g z t))
    (T : Bounds r → Closing.Open (ambient q t))
    (opposite : ∀ a b w, d.readout x a b w = independentRaw g z t ht (T w) a b)
    (l : Labels (Device.words g z t))
    (thin : Thin B) (f : Fits τ (mixed a (spread (J ⊕ J) r)))
    (aligned : ∀ y, expose thin γ f u y = parallelRaw g z t (fun j => T (flatten _ r y j)) l)
    (source : Family k Γ _ N u) (cuts : OrdinaryCuts u) (nz : value u τ ≠ 0) :
    ∀ p : U × Bool, FullAt x (keep p) (r p) := by
  obtain ⟨y,m⟩ := source.minimum hg hq ⊤
  have v : γ.Admissible y τ := by by_contra l; exact nz (m.zero γ τ l)
  exact opposite_full g z t ht hs d T opposite l thin f aligned m
    (m.regular cuts (fun i => ⟨τ i,v.2 i⟩)) v

end Holant.Layout.Network.Faces
