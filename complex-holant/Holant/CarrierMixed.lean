import Holant.CarrierFrames
import Holant.TwistPhysicalFormula

/-!
# Canonical cross terms for the opposite line coordinates

The dimension factor is assigned to the row functional. This choice
fixes coordinates, without adding any physical unary table.
-/

open Matrix
noncomputable section
namespace Holant.Measurement.Device
open Classical Tower Reversed
variable {Γ : Menu} {k : Subfield ℂ} {W J : Type} [Fintype W] [DecidableEq W]
  [Fintype J] [DecidableEq J] [Nonempty J] {w : Bundle W} {v : J → J ⊕ J → ℤ}
  (d : Device k Γ w v)

def up (b : d.B) (x : d.G b) : Matrix (d.D b × d.D b) (Fin 1) ℂ :=
  Matrix.of fun z _ => ((d.P b).U x).val z.1 z.2

def down (b : d.B) (x : d.G b) : Matrix (Fin 1) (d.D b × d.D b) ℂ :=
  Matrix.of fun _ z => (Fintype.card (d.D b) : ℂ)⁻¹ * (((d.P b).U x)⁻¹).val z.2 z.1

theorem up_down (b : d.B) (x y : d.G b) :
    d.up b x * d.down b y = Shift.endsGate (d.P b) x y := by
  ext i j
  rw [mul_apply,Fintype.sum_unique,up,down,Shift.endsGate,Closing.cross]
  simp only [of_apply,Matrix.smul_apply,smul_eq_mul]
  ring

def factors : Cuts (W × W) (fun _ : Σ b, d.G b => Fin 1) :=
  ⟨fun i => d.S.matrixSpace.put i.1 * d.up i.1 i.2,
    fun i => d.down i.1 i.2 * d.S.matrixSpace.read i.1⟩

theorem factors_mul (b : d.B) (x y : d.G b) :
    d.factors.E ⟨b,x⟩ * d.factors.R ⟨b,y⟩ = d.S.matrixSpace.into b (Shift.endsGate (d.P b) x y) := by
  rw [factors,Corners.into,← up_down,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]

theorem factors_same (x : Σ b, d.G b) : d.factors.E x * d.factors.R x = d.S.mixed d.P x := by
  obtain ⟨b,x⟩ := x
  rw [d.factors_mul,Shift.endsGate_same]
  exact (d.S.mixed_eq d.P ⟨b,x⟩).symm

abbrev orientedCarrier := d.valueCarrier.reframe d.factors d.factors_same

theorem oriented (b : d.B) (x y : d.G b) :
    (d.orientedCarrier.E * d.orientedCarrier.c.E ⟨b,x⟩) *
      (d.orientedCarrier.c.R ⟨b,y⟩ * d.orientedCarrier.R) =
    d.S.matrixSpace.into b (Shift.endsGate (d.P b) x y) :=
  (d.valueCarrier.crossed d.factors d.factors_same _ _).trans (d.factors_mul b x y)

end Holant.Measurement.Device
