import Holant.FaceSlice

/-! # Physical realization of an independent choice of line ends -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Compression Tower Measurement.Closing Measurement.Device
variable {M U X : Type} [Fintype M] [DecidableEq M] [Fintype U] [DecidableEq U] [Fintype X]
    {A : M → Edge} {S : U → Edge} {P : M → Port} {Q : U → Port}
    {G : X → Ports (M ⊕ U)} {k : Subfield ℂ} {Γ : Menu}
    {l : Profile A} {r : Profile S}

variable (p : LabelsFor k Γ (edges A S) G) (c : Compression.Closed G)

theorem exposed_entry (a : Thin A) (L : Ops (physicalTypes A) P)
    (D : Ops (physicalTypes S) Q) (l : Profile A) (r : Profile S)
    (x : State (ports P Q) G) (z : Bounds r) :
    expose a (asClosed p c) (label_fit p (mixed l r))
      (p.expose (push (ops L D) x)) z =
      close (transform D r x z) (gate L l) := by
  rw [expose,Function.comp_apply,projected p c,mulVec,dotProduct,
    ← (index P Q).sum_comp,Fintype.sum_prod_type,close,transform,Matrix.sum_mul,trace_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Matrix.smul_mul,trace_smul,smul_eq_mul,Fintype.sum_prod_type]
  change _ = _ * close (slice x w) (gate L l)
  rw [close_expand,Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  change across (part (mixed l r) (ops L D)) (trim a l r z) (patch u v w) *
    raw x (patch u v w) = across (part r D) z w *
      (raw x (patch u v w) * ∏ i, gate L l i (v i) (u i))
  rw [part_split]
  ring

def routing (a : Thin A) (r : Profile S) {V : M → Type}
    (name : ∀ i, V i → (A i).sectors.I) : Lines p.node r V where
  thin := a
  closed := asClosed p c
  name := name
  choose x y := label p (mixed (endsAt name x y) r)
  fit _ _ := label_fit _ _

theorem routing_entry (a : Thin A) (L : Ops (physicalTypes A) P)
    (D : Ops (physicalTypes S) Q) (r : Profile S) {V : M → Type}
    (name : ∀ i, V i → (A i).sectors.I) (x : State (ports P Q) G)
    (b h : Labels V) (z : Bounds r) :
    (routing p c a r name).readout (p.expose (push (ops L D) x)) b h z =
      close (transform D r x z) (gate L (endsAt name b h)) :=
  exposed_entry p c a L D _ r x z

end Holant.Layout.Network.Faces
