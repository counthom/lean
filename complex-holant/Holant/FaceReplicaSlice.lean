import Holant.FaceSliceValue

/-!
# Resolving the retained coordinates after taking tensor powers

Each sheet gets independently specified values on all residual slots.
The measured coordinates are grouped into a single port at each edge.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Compression Tower Measurement.Closing Measurement.Device
variable {M U X : Type} [Fintype M] [DecidableEq M] [Fintype U] [DecidableEq U] [Fintype X]
    {A : M → Edge} {S : U → Edge} {P : M → Port} {Q : U → Port}
    {G : X → Ports (M ⊕ U)} {k : Subfield ℂ} {Γ : Menu}
    {l : Profile A} {r : Profile S}
variable {K Y : Type} [Fintype K] [DecidableEq K] [Fintype Y] {H : M → Port}
    {N : Y → Ports (M ⊕ K × U)}
    {x : State (ports P Q) G}

abbrev layers (K : Type) (Q : U → Port) := fun j : K × U => Q j.2

def copiedOps (K : Type) (D : Ops (physicalTypes S) Q) :
    Ops (physicalTypes (copies K S)) (layers K Q) := fun i b => D i.2 b

def distribute (K : Type) (Q : U → Port) : (K → Ends Q) ≃ Ends (layers K Q) where
  toFun w p := w p.1.1 (p.1.2,p.2)
  invFun v j p := v ((j,p.1),p.2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq K] [DecidableEq U] in
theorem copied_part (D : Ops (physicalTypes S) Q) (r : Profile S)
    (z : Bounds (spread K r)) (w : K → Ends Q) :
    across (part (spread K r) (copiedOps K D)) z (distribute K Q w) =
      ∏ j, across (part r D) (flatten K r z j) (w j) := by
  simp only [across,of_apply,Fintype.prod_prod_type]
  rfl

def copiedEntry (e : ∀ i, (H i).ι ≃ (K → (P i).ι)) (x : State (ports P Q) G)
    (y : State (ports H (layers K Q)) N) :=
  ∀ (u v : Boundary (Measurement.Device.physical H)) (w : K → Ends Q),
    slice y (distribute K Q w) u v =
      ∏ j, slice x (w j) (fun i => e i (u i) j) (fun i => e i (v i) j)

omit [DecidableEq M] in
theorem copied_read (D : Ops (physicalTypes S) Q) (r : Profile S)
    (e : ∀ i, (H i).ι ≃ (K → (P i).ι)) {y : State (ports H (layers K Q)) N}
    (h : copiedEntry e x y) (z : Bounds (spread K r)) :
    transform (copiedOps K D) (spread K r) y z =
      (Measurement.tensor fun j => transform D r x (flatten K r z j)).submatrix
        (bySheet e) (bySheet e) := by
  ext u v
  let f (j : K) (w : Ends Q) :=
    across (part r D) (flatten K r z j) w * slice x w (fun i => e i (u i) j) (fun i => e i (v i) j)
  simp only [transform,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,submatrix_apply,
    Measurement.tensor,of_apply]
  change _ = ∏ j, ∑ w, f j w
  rw [← (distribute K Q).sum_comp,Fintype.prod_sum f]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [copied_part,h,← Finset.prod_mul_distrib]

end Holant.Layout.Network.Faces
