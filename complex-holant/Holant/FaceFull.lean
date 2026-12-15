import Holant.FaceMissing

/-!
# Every signed edge of the open product survives orbit limits

In these coordinates the assertion is intrinsic to the tensor. Its
presentation by a graph and the number of vertices can be forgotten.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Strand Frozen
variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {x y : Data R N} {t : Choice N} {c : Closed R N}
variable {d : Profile R} {z : TableAt t}


variable [DecidableEq E]

def Orbit (d : Profile R) (v w : Bounds d → ℂ) :=
  w ∈ zClosure id (Set.range fun g => across (changes d g) *ᵥ v)

def Robust (d : Profile R) (v : Bounds d → ℂ) :=
  ∀ w, Orbit d v w → ∀ a (L : Sq (Space d a)), Residual.axis a L *ᵥ w = 0 → L = 0

def UnitsAt (z : TableAt t) :=
  ∀ i j, HasUnit z () ⟨i,j⟩ ((N i).sector (t i) j)

theorem read_orbit (c : Closed R N) (h : Fits t d) {w : Bounds d → ℂ}
    (m : Orbit d (read c h z) w) :
    InOrbit (Vertex.wire (vertices R (oneNode t))) z (write c h w) := by
  refine zClosure_map (F := write c h) (c := id) (d := cells) ?_ m ?_
  · intro j
    exact PolyFn.var id ((place c h).symm ((spine t).place.symm j.2))
  rintro _ ⟨g,rfl⟩
  dsimp only
  rw [← read_move,write_read]
  exact mem_zClosure ⟨g,rfl⟩

theorem read_separate (c : Closed R N) (h : Fits t d) (m : UnitsAt z)
    (a : E × Bool) (L : Sq (Space d a))
    (l : Residual.axis a L *ᵥ read c h z = 0) : L = 0 := by
  obtain ⟨p,rfl⟩ := c.equiv.surjective a
  rw [read,axis_place] at l
  by_contra n
  apply matrix_ne (recast (R := R) (e := (address R N p).1) (h p)) L n
  apply Frozen.separate (m p.1 p.2)
  funext u
  obtain ⟨v,rfl⟩ := (place c h).surjective u
  exact congrFun l v

theorem read_robust (c : Closed R N) (h : Fits t d) (m : UnitsAt z) :
    Robust d (read c h z) := by
  intro w l
  have g : UnitsAt (write c h w) := fun i j => (m i j).follow (read_orbit c h l)
  have f := read_separate c h g
  rwa [read_write] at f

theorem sample_robust {k k' : Subfield ℂ} {Γ : Menu} (m : Minimum k k' Γ R N x y)
    (f : Regular y) (a : c.Admissible y t) (h : Fits t d) : Robust d (sample c h x) :=
  read_robust c h (merged_unit m f a)

end Holant.Layout.Network.Faces
