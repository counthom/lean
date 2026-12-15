import Holant.PowerMeasured

/-! # The value of one matching local sector assignment -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Compression Tower
variable {E X : Type} [Fintype E] [Fintype X] [DecidableEq E]
    {W : E → Port} {R : E → Edge} {G : X → Ports E}
    {k : Subfield ℂ} {Γ : Menu}
    (p : LabelsFor k Γ R G) (c : Compression.Closed G)

abbrev Sections (R : E → Edge) := ∀ i, (R i).sectors.I
abbrev sameProfile (b : Sections R) : Profile R := fun a => b a.1

def readMasks (D : Ops (physicalTypes R) W) (b : Sections R) :
    Ops (physicalTypes R) W :=
  fun i s => sectorMask (R i).sectors s (b i) * D i s

def gates (D : Ops (physicalTypes R) W) (b : Sections R) :=
  fun i => (D i false)ᵀ * (R i).sectors.P (b i) * D i true

omit [DecidableEq E] [Fintype E] in
theorem bond (D : Ops (physicalTypes R) W) (b : Sections R) (i : E) :
    (readMasks D b i true)ᵀ * readMasks D b i false = (gates D b i)ᵀ := by
  let T := (R i).sectors
  have h : T.P (b i) * T.P (b i) = T.P (b i) := by
    rw [← T.laws.proj,Matrix.mul_assoc,← Matrix.mul_assoc (T.c.R _),
      T.laws.retract,Matrix.one_mul]
  change ((T.P (b i) * D i true))ᵀ * ((T.P (b i))ᵀ * D i false) =
    ((D i false)ᵀ * T.P (b i) * D i true)ᵀ
  rw [transpose_mul,transpose_mul,transpose_mul,transpose_transpose,
    Matrix.mul_assoc,← Matrix.mul_assoc (T.P (b i))ᵀ,← transpose_mul,h]

omit [DecidableEq E] in
theorem label_value (D : Ops (physicalTypes R) W) (x : State W G) (b : Sections R) :
    value (p.expose (push D x)) (label p (sameProfile b)) =
      closedValue (push (readMasks D b) x) := by
  rw [value,closedValue]
  apply congrArg (contraction R p.node)
  funext i
  rw [p.original_eq,tensor_push,tensor_push,mulVec_mulVec,across_mul]
  apply congrArg (fun M => across M *ᵥ tensor x i)
  funext j
  exact congrArg (fun s => LabelsFor.mask R G i j s * atPorts D G i j)
    (label_fit p (sameProfile b) ⟨i,j⟩).symm

include c in
theorem through_gates (D : Ops (physicalTypes R) W) (x : State W G) (b : Sections R) :
    value (p.expose (push D x)) (label p (sameProfile b)) =
      ∑ w : Ends W, raw x w * ∏ i, gates D b i (w (i,false)) (w (i,true)) := by
  rw [label_value,pushed_value c,← (toEnds c W).sum_comp]
  refine Finset.sum_congr rfl fun w _ => congrArg (raw x w * ·) ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [bond,transpose_apply]
  change gates D b i (coordsAt c (restrictEnds G w) (i,false))
    (coordsAt c (restrictEnds G w) (i,true)) = _
  rw [coords_restrict]

end Holant.Layout.Network.Faces
