import Holant.FaceDefect

/-! # Line labels may vary when testing a missing residual direction -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Strand Frozen
variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {x y : Data R N} {t : Choice N} {c : Closed R N}
variable {M U : Type} [Fintype M] [Fintype U] [DecidableEq M] [DecidableEq U] {A : M → Edge} {S : U → Edge}
    {l : Profile A} {r : Profile S}
variable {F : X → Node (edges A S)} {γ : Closed (edges A S) F}
    {u : Data (edges A S) F} {τ : Choice F}

theorem Defect.exposed (a : Thin A) (h : Fits τ (mixed l r))
    (p : U × Bool) (L : Sq (Space r p)) (m : Defect u (keep p) (r p) L) :
    Residual.axis p L *ᵥ expose a γ h u = 0 := by
  have v := Defect.zero (d := mixed l r) (a := keep p) (L := L) γ h m
  rw [expose,trim_axis]
  erw [v]
  rfl

omit [DecidableEq M] [DecidableEq U] in
theorem expose_poly (a : Thin A) (γ : Closed (edges A S) F) (h : Fits τ (mixed l r))
    (w : Bounds r) :
    PolyFn cells (fun v : Data (edges A S) F => expose a γ h v w) :=
  poly_sample γ h (trim a l r w)

end Holant.Layout.Network.Faces
