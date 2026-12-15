import Holant.FaceProjection

/-! # Cutting the measured and residual edges separately -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Compression Tower Measurement.Closing Measurement.Device
variable {M U X : Type} [Fintype M] [DecidableEq M] [Fintype U] [DecidableEq U] [Fintype X]
    {A : M → Edge} {S : U → Edge} {P : M → Port} {Q : U → Port}
    {G : X → Ports (M ⊕ U)} {k : Subfield ℂ} {Γ : Menu}
    {l : Profile A} {r : Profile S}

abbrev ports (P : M → Port) (Q : U → Port) : M ⊕ U → Port := Sum.elim P Q

def patch (x y : Boundary (Measurement.Device.physical P)) (w : Ends Q) : Ends (ports P Q)
  | (.inl i,b) => if b then x i else y i
  | (.inr i,b) => w (i,b)

def index (P : M → Port) (Q : U → Port) :
    Ends Q × Boundary (Measurement.Device.physical P) × Boundary (Measurement.Device.physical P) ≃ Ends (ports P Q) where
  toFun z := patch z.2.1 z.2.2 z.1
  invFun v := (fun a => v (.inr a.1,a.2),fun i => v (.inl i,true),fun i => v (.inl i,false))
  left_inv _ := rfl
  right_inv v := by
    funext a
    obtain ⟨i,b⟩ := a
    cases i <;> cases b <;> rfl

def slice (x : State (ports P Q) G) (w : Ends Q) : Open (Measurement.Device.physical P) :=
  Matrix.of fun u v => raw x (patch u v w)

def transform (D : Ops (physicalTypes S) Q) (r : Profile S)
    (x : State (ports P Q) G) (z : Bounds r) : Open (Measurement.Device.physical P) :=
  ∑ w : Ends Q, across (part r D) z w • slice x w

def ops (L : Ops (physicalTypes A) P) (D : Ops (physicalTypes S) Q) :
    Ops (physicalTypes (edges A S)) (ports P Q)
  | .inl i => L i
  | .inr i => D i

def gate (L : Ops (physicalTypes A) P) (l : Profile A) (i : M) : Sq (P i).ι :=
  Matrix.of fun v u =>
    part l L (i,false) (Classical.arbitrary _) v *
      part l L (i,true) (Classical.arbitrary _) u

omit [DecidableEq M] [DecidableEq U] in
theorem part_split (a : Thin A) (L : Ops (physicalTypes A) P) (D : Ops (physicalTypes S) Q)
    (l : Profile A) (r : Profile S) (z : Bounds r) (u v : Boundary (Measurement.Device.physical P)) (w : Ends Q) :
    across (part (mixed l r) (ops L D)) (trim a l r z) (patch u v w) =
      (∏ i, gate L l i (v i) (u i)) * across (part r D) z w := by
  simp only [across,of_apply,Fintype.prod_prod_type,Fintype.prod_sum_type]
  refine congrArg₂ (· * ·) ?_ rfl
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.prod_bool,mul_comm]
  rfl

end Holant.Layout.Network.Faces
