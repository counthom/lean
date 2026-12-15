import Holant.ActiveProjection
import Holant.GraphOrdinary

/-!
# Input networks before introducing any labels or sectors

An edge may be signed either way. Its two occurrences may be at the
same vertex. The edge tags below belong only to the analysis.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Compression
open Classical Replica Residual Network

structure Ports (E : Type) where
  I : Type
  [fi : Fintype I]
  [di : DecidableEq I]
  edge : I → E
  sign : I → Bool

attribute [instance] Ports.fi Ports.di

variable {E X : Type} (W : E → Tower.Port) (G : X → Ports E)

abbrev oneSector (p : Tower.Port) : Sectors p.ι where
  I := Unit
  V _ := p.ι
  P _ := 1
  c := ⟨fun _ => 1,fun _ => 1⟩
  laws := ⟨fun _ => Matrix.one_mul _,fun _ => Matrix.one_mul _,
    fun _ _ h => (h (Subsingleton.elim _ _)).elim⟩
  total := Fintype.sum_unique _

abbrev edges (e : E) : Edge := ⟨W e,oneSector (W e)⟩

abbrev nodes (i : X) : Node (edges W) where
  label := Tower.port Bundle.empty
  I := (G i).I
  edge := (G i).edge
  sign := (G i).sign
  sector _ _ := ()

abbrev Addr := Σ i, (G i).I

def atEdge (z : Addr G) : E × Bool := ((G z.1).edge z.2,(G z.1).sign z.2)

def Closed (G : X → Ports E) := Function.Bijective (atEdge G)

abbrev rowSpace (i : X) (j : (G i).I) := (W ((G i).edge j)).ι
abbrev Inputs := ∀ i, (∀ j, rowSpace W G i j) → ℂ
abbrev incidence (i : X) (j : (G i).I) :=
  (W ((G i).edge j)).wire.side ((G i).sign j)

variable [Fintype E] [Fintype X]

abbrev tag (e : E) := small (edges W) e ()
abbrev site (i : X) (j : (G i).I) := (tag W ((G i).edge j)).side ((G i).sign j)
abbrev panelAt (i : X) := piece (edges W) (nodes W G) i ()
abbrev State := Data (edges W) (nodes W G)
abbrev wires := Vertex.wire (vertices (edges W) (nodes W G))

def pack (u : Inputs W G) : State W G :=
  fun z a => u z.1 ((panelAt W G z.1).place.symm a)

variable {W G}

abbrev tensor (x : State W G) : Inputs W G :=
  fun i => row (edges W) (nodes W G) x i ()

def closedValue (x : State W G) := contraction (edges W) (nodes W G) (tensor x)

theorem tensor_pack (u : Inputs W G) : tensor (pack W G u) = u := by
  funext i z
  exact congrArg (u i) ((panelAt W G i).place.symm_apply_apply z)

theorem pack_tensor (x : State W G) : pack W G (tensor x) = x := by
  funext z v
  exact congrArg (x z) ((panelAt W G z.1).place.apply_symm_apply v)

theorem value_eq (x : State W G) :
    Network.value x (fun _ => ()) = closedValue x := by
  have he (i : X) : source (edges W) (nodes W G) i () = fun j => (1 : Sq (rowSpace W G i j)) := by
    funext j
    change (oneSector (W ((G i).edge j))).source () ((G i).sign j) = _
    cases (G i).sign j
    · exact transpose_one
    rfl
  unfold Network.value closedValue original
  simp_rw [he,across_one,one_mulVec]

theorem site_move (x : State W G) (g : Change) (i : X) :
    tensor (actOn (wires W G) x g) i =
      across (fun j => g.matrix (site W G i j)) *ᵥ tensor x i :=
  row_move x g i ()

end Holant.Layout.Compression
