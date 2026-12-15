import Holant.TwistDevice

/-! # The expansion on the original physical slots -/

open Matrix
noncomputable section
namespace Holant.Measurement.Device
open Classical Tower Closing Residual.Scaling.Words
variable {Γ : Menu} {k : Subfield ℂ} {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {v : J → J ⊕ J → ℤ}
    {E I : Type} [Fintype E] [DecidableEq E] {q : I → Port}
    (g : ∀ j, Device k Γ (q j).wire v) (z : ∀ j, (g j).B) (t : E → I)
    {σ : Equiv.Perm E} (ht : ∀ i, t (σ i) = t i) {s : Finset E}

abbrev portAt (q : I → Port) (t : E → I) (i : E) := q (t i)
abbrev deviceAt (i : E) : Device k Γ (portAt q t i).wire v := g (t i)
abbrev sectorAt (i : E) : (deviceAt g t i).B := z (t i)
abbrev ambient (q : I → Port) (t : E → I) := physical (portAt q t)
abbrev reduceAt := restricted (p := portAt q t) (deviceAt g t) (sectorAt g z t)


def parallelRaw (T : J ⊕ J → Open (ambient q t)) (l : Boundary (words g z t)) :=
  let e := bySheet (sections (p := portAt q t) (deviceAt g t))
  close ((tensor T).submatrix e e)
    (choose (firstGates (p := portAt q t) (deviceAt g t) (sectorAt g z t)) l)

def crossing (i : E) (x y : rays g z t i) : Sq ((q (t i)).ι × (q (t i)).ι) :=
  (g (t i)).S.matrixSpace.into (z (t i)) (Shift.endsGate (operators g z (t i)) x y)

def independentRaw (T : Open (ambient q t)) (x y : Boundary (rays g z t)) :=
  close (auxiliary T (dummy (ambient q t) σ (sizes σ (physical q) t ht)))
    (fun i => crossing g z t i (x i) (y i))

theorem parallel_restrict (T : J ⊕ J → Open (ambient q t)) (l : Boundary (words g z t)) :
    parallelRaw g z t T l = parallel g z t (fun j => reduceAt g z t (T j)) l := by
  let S := spaces (p := portAt q t) (deviceAt g t)
  let b := sectorAt g z t
  let u := sections (p := portAt q t) (deviceAt g t)
  let e := bySheet u
  let N := (tensor T).submatrix e e
  have r : restrict (fun i => (S i).replicas (u i)) b N =
      (tensor fun j => reduceAt g z t (T j)).submatrix (byCopy (domain g z t) _) (byCopy (domain g z t) _) := by
    rw [restrict,sheet_read,sheet_put]
    unfold N e
    rw [submatrix_mul_equiv,submatrix_mul_equiv,← rectangle_sq,rectangle_mul,rectangle_mul]
    rfl
  have w := contraction (fun i => (S i).replicas (u i)) b N
    (fun i => (operators g z (t i)).measurement v (l i))
  rw [r] at w
  exact w

theorem independent_restrict (T : Open (ambient q t)) (x y : Boundary (rays g z t)) :
    independentRaw g z t ht T x y = independent g z t ht (reduceAt g z t T) x y := by
  let S := spaces (p := portAt q t) (deviceAt g t)
  let b := sectorAt g z t
  let w := sizes σ (physical q) t ht
  let r := sizes σ (SectorAt g z) t ht
  have e := contraction (fun i => (S i).matrixSpace) b (auxiliary T (dummy _ σ w))
    (fun i => Shift.endsGate (operators g z (t i)) (x i) (y i))
  have p := typed σ (physical q) (SectorAt g z) t ht (fun j => (g j).S.read (z j))
  rw [physical_dummy S b σ w r p T] at e
  exact e

end Holant.Measurement.Device
