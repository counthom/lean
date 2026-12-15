import Holant.PhaseNonzero
import Holant.GraphResponses
import Holant.ExposeValue

/-!
# Reading the measured network directly from its vertex tables

A profile selects the word at each vertex by putting the prescribed
sectors on all its slots. No consistency is required between ends.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Compression Tower
variable {E X : Type} [Fintype E] [Fintype X] [DecidableEq E]
    {W : E → Port} {R : E → Edge} {G : X → Ports E}
    {k : Subfield ℂ} {Γ : Menu} {d : Profile R}
    (p : LabelsFor k Γ R G) (c : Compression.Closed G)

def label (d : Profile R) : Choice p.node :=
  fun i => (p.p i).place (fun j => d (atEdge G ⟨i,j⟩))

omit [Fintype E] [Fintype X] [DecidableEq E] in
theorem label_fit (d : Profile R) : Fits (label p d) d := by
  intro z
  exact (congrFun ((p.p z.1).place.symm_apply_apply (fun j => d (atEdge G ⟨z.1,j⟩))) z.2).symm

abbrev asClosed (p : LabelsFor k Γ R G) (c : Compression.Closed G) : Closed R p.node := c

abbrev part (d : Profile R) (D : Ops (physicalTypes R) W) (a : E × Bool) :
    Matrix (Space d a) (W a.1).ι ℂ :=
  sectorRead (R a.1).sectors (d a) a.2 * D a.1 a.2

omit [Fintype E] [Fintype X] [DecidableEq E] in
theorem part_move (D : Ops (physicalTypes R) W) (d : Profile R)
    (u : Bounds d) (w : Ends W) (i : X) (j : (G i).I) :
    (p.readAt i (label p d i) j * atPorts D G i j)
      (place (asClosed p c) (label_fit p d) u ⟨i,j⟩) (restrictEnds G w i j) =
    part d D (atEdge G ⟨i,j⟩) (u (atEdge G ⟨i,j⟩)) (w (atEdge G ⟨i,j⟩)) := by
  have g (a : E × Bool) {s r : (R a.1).sectors.I} (e : s = r)
      (v : (R a.1).sectors.V s) :
      (sectorRead (R a.1).sectors r a.2 * D a.1 a.2) (recast (R := R) (e := a.1) e v) (w a) =
      (sectorRead (R a.1).sectors s a.2 * D a.1 a.2) v (w a) := by
    subst r; rfl
  exact g (atEdge G ⟨i,j⟩) (label_fit p d ⟨i,j⟩) _

abbrev raw (x : State W G) (w : Ends W) := ∏ i, tensor x i (restrictEnds G w i)

def toEnds (c : Compression.Closed G) (W : E → Port) : Ends W ≃ Compression.Config W G where
  toFun := restrictEnds G
  invFun := coordsAt c
  left_inv := coords_restrict c
  right_inv := restrict_coords c

end Holant.Layout.Network.Faces
