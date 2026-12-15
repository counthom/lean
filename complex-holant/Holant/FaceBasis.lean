import Holant.OpenTransfer

/-!
# Reading a selected network with both ends of each edge open

Reindex the uncontracted product by signed edge addresses. A profile
specifies the sector on each end separately, so a line may have
different labels at the positive and negative ends.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Strand Frozen
variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {x y : Data R N} {t : Choice N} {c : Closed R N}

abbrev Profile (R : E → Edge) := ∀ a : E × Bool, (R a.1).sectors.I
abbrev Space (d : Profile R) (a : E × Bool) := (R a.1).sectors.V (d a)
abbrev Bounds (d : Profile R) := ∀ a, Space d a
abbrev Grid (t : Choice N) := ∀ p : Incidence R N, letter R N p.1 (t p.1) p.2
abbrev TableAt (t : Choice N) := Data R (oneNode t)

def Fits (t : Choice N) (d : Profile R) := ∀ p, d (address R N p) = atPort t p

variable {d : Profile R}

def recast {e : E} {s r : (R e).sectors.I} (q : s = r) :
    (R e).sectors.V s ≃ (R e).sectors.V r := Equiv.cast (congrArg (R e).sectors.V q)

def place (c : Closed R N) (h : Fits t d) : Bounds d ≃ Grid t :=
  ((Equiv.piCongrLeft (Space d) c.equiv).symm).trans
    (Equiv.piCongrRight fun p => recast (R := R) (e := (address R N p).1) (h p))

omit [Fintype E] [Fintype X] in
theorem placed (c : Closed R N) (h : Fits t d) (u : Bounds d) (p : Incidence R N) :
    place c h u p = recast (R := R) (e := (address R N p).1) (h p) (u (c.equiv p)) := rfl

def read (c : Closed R N) (h : Fits t d) (z : TableAt t) : Bounds d → ℂ :=
  row R (oneNode t) z () () ∘ place c h

def write (c : Closed R N) (h : Fits t d) (v : Bounds d → ℂ) : TableAt t :=
  fun _ => v ∘ (place c h).symm ∘ (spine t).place.symm

theorem read_write (c : Closed R N) (h : Fits t d) (v : Bounds d → ℂ) :
    read c h (write c h v) = v := by
  funext u
  change v ((place c h).symm ((spine t).place.symm ((spine t).place (place c h u)))) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

theorem write_read (c : Closed R N) (h : Fits t d) (z : TableAt t) :
    write c h (read c h z) = z := by
  funext a
  obtain ⟨⟨⟩,⟨⟩⟩ := a
  funext u
  change z ⟨(),()⟩ ((spine t).place (place c h ((place c h).symm ((spine t).place.symm u)))) = _
  erw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]

def sample (c : Closed R N) (h : Fits t d) (x : Data R N) := read c h (merge t x)

theorem sample_eq (c : Closed R N) (h : Fits t d) (x : Data R N) (u : Bounds d) :
    sample c h x u = ∏ i, row R N x i (t i) (fun j => place c h u ⟨i,j⟩) := by
  rw [sample,read,Function.comp_apply,merge_row]
  rfl

end Holant.Layout.Network.Faces
