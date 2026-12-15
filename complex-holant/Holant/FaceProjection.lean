import Holant.FacePhysical

/-! # The exposed open product is the physical matrix transform -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Compression Tower
variable {E X : Type} [Fintype E] [Fintype X] [DecidableEq E]
    {W : E → Port} {R : E → Edge} {G : X → Ports E}
    {k : Subfield ℂ} {Γ : Menu} {d : Profile R}
    (p : LabelsFor k Γ R G) (c : Compression.Closed G)

theorem projected (D : Ops (physicalTypes R) W) (x : State W G) (d : Profile R) :
    sample (asClosed p c) (label_fit p d) (p.expose (push D x)) =
      across (part d D) *ᵥ raw x := by
  funext u
  rw [sample_eq]
  let Z := label p d
  let L (i : X) (j : (G i).I) := p.readAt i (Z i) j * atPorts D G i j
  let b (i : X) (j : (G i).I) := place (asClosed p c) (label_fit p d) u ⟨i,j⟩
  let f (i : X) (a : ∀ j, rowSpace W G i j) :=
    across (L i) (b i) a * tensor x i a
  have g (i) : row R p.node (p.expose (push D x)) i (Z i) (b i) = ∑ a, f i a := by
    rw [p.exposed_row,tensor_push,mulVec_mulVec,across_mul]
    rfl
  change (∏ i, row R p.node (p.expose (push D x)) i (Z i) (b i)) = _
  simp_rw [g]
  rw [Fintype.prod_sum f,← (toEnds c W).sum_comp,mulVec,dotProduct]
  refine Finset.sum_congr rfl fun w _ => ?_
  change (∏ i, across (L i) (b i) (restrictEnds G w i) * tensor x i (restrictEnds G w i)) = _
  rw [Finset.prod_mul_distrib]
  apply congrArg (· * raw x w)
  let H := fun a => part d D a (u a) (w a)
  have e := (asClosed p c).equiv.prod_comp H
  rw [Fintype.prod_sigma] at e
  refine Eq.trans (Finset.prod_congr rfl fun i _ => ?_) e
  exact Finset.prod_congr rfl fun j _ => part_move p c D d u w i j

end Holant.Layout.Network.Faces
