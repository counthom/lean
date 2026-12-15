import Holant.TwistFormula
import Holant.PhasePairing

/-!
# The polynomial identity for any simultaneous family of devices

The entries on different sheets may be unrelated. The same coefficient
array works for every tuple of open boundary matrices.
-/

open Matrix
noncomputable section
namespace Holant.Measurement.Device
open Classical Tower Closing Residual.Scaling.Words
variable {Γ : Menu} {k : Subfield ℂ} {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {v : J → J ⊕ J → ℤ}
    {E I : Type} [Fintype E] [DecidableEq E] {q : I → Port}
    (g : ∀ j, Device k Γ (q j).wire v) (z : ∀ j, (g j).B) (t : E → I)
    {σ : Equiv.Perm E} (ht : ∀ i, t (σ i) = t i) {s : Finset E}

theorem sector_central {W : Type} [Fintype W] [DecidableEq W] {w : Bundle W}
    (d : Device k Γ w v) (b : d.B) (x : J → d.G b) (u : d.G b) :
    Commute ((d.P b).measurement v x)
      (tensor fun _ : J ⊕ J => ((d.P b).U u).val) := by
  apply (d.S.replicas (doubles d.e)).into_injective b
  rw [← Corners.into_mul,← Corners.into_mul]
  exact (d.centralized ⟨b,x⟩ u).eq

abbrev operators := fun i => (g i).P (z i)
abbrev domain := fun i => SectorAt g z (t i)
abbrev rays := fun i => RayAt g z (t i)
abbrev words := fun i => wordLines g z (t i)

def parallel (T : J ⊕ J → Open (domain g z t)) (l : Boundary (words g z t)) :=
  Shift.equal (D := SectorAt g z) (b := t) T
    (fun i => (operators g z (t i)).measurement v (l i))

def independent (T : Open (domain g z t)) (x y : Boundary (rays g z t)) :=
  Shift.opposite ht (operators g z) T x y

theorem shift_expansion (hs : Starts σ s) (l : Boundary (words g z t)) :
    ∃ c : (J ⊕ J → Boundary (rays g z t)) → ℂ, ∀ T : J ⊕ J → Open (domain g z t),
      parallel g z t T l =
        ∑ x, c x * ∏ j, independent g z t ht (T j) (x j)
          (fun i => x (Shift.byEdge (J ⊕ J) s i j) i) :=
  Shift.formula ht (operators g z) hs
    (fun i => (operators g z (t i)).measurement v (l i))
    (fun i u => sector_central (g (t i)) (z (t i)) (l i) u)

end Holant.Measurement.Device
