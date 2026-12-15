import Holant.RegularSlots

/-!
# A single open chart for a simultaneous limit

At the target the determinant is one. Along the orbit we can compare
the moving frame with any fixed splitting of the source projection.
The two signed comparison matrices are inverse transposes.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Compression
open Classical Replica Residual

variable {A B I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {F J : Matrix A B ℂ} {L : Matrix B A ℂ} {P Q : Sq A}

def fromFrame (F : Matrix A B ℂ) (P : Sq A) :=
  (restrictGate F P)⁻¹ * Fᴴ * P

omit [DecidableEq A] in
theorem Aligned.unit (h : Aligned Q F) : IsUnit (restrictGate F Q) := by
  rw [restrictGate,h.split.1]
  exact isUnit_one

omit [DecidableEq A] in
theorem Aligned.inverse (h : Aligned Q F) : fromFrame F Q * F = 1 := by
  rw [fromFrame,restrictGate,h.split.1,inv_one,Matrix.one_mul,h.split.1]

omit [DecidableEq A] in
theorem Aligned.adjoint (h : Aligned Q F) : (Q * F)ᵀ * bar F = 1 := by
  rw [h.fixes]
  exact h.frame.rightInverse

theorem moving_change {S T : Sq A} (r : Tᵀ * S = 1)
    (e : P = S * (J * L) * Tᵀ) (h : IsUnit (restrictGate F P)) :
    ∃ U V : Sq B, V * U = 1 ∧ fromFrame F P * S = U * L ∧ (P * F)ᵀ * T = Vᵀ * Jᵀ := by
  let C := (restrictGate F P)⁻¹
  let U := C * Fᴴ * S * J
  let V := L * Tᵀ * F
  have g : U * V = 1 := by
    calc U * V = C * (Fᴴ * (S * (J * L) * Tᵀ) * F) := by simp only [U,V,Matrix.mul_assoc]
         _ = 1 := by rw [← e]; exact nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp h)
  refine ⟨U,V,mul_eq_one_comm.mp g,?_,?_⟩
  · change C * Fᴴ * P * S = _
    rw [Matrix.mul_assoc,show P * S = S * (J*L) by rw [e,Matrix.mul_assoc,r,Matrix.mul_one]]
    simp only [U,Matrix.mul_assoc]
  rw [← transpose_mul,show (P*F)ᵀ * T = (Tᵀ * (P*F))ᵀ by rw [transpose_mul Tᵀ,transpose_transpose],
    ← Matrix.mul_assoc,show Tᵀ * P = (J*L)*Tᵀ by
      rw [e,← Matrix.mul_assoc,← Matrix.mul_assoc,r,Matrix.one_mul]]
  simp only [V,Matrix.mul_assoc]

variable {U : Type*} {p : U → I → ℂ} {v : U} {D : U → Sq A}

omit [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem poly_restriction (h : PolyMatrix p D) (F : Matrix A B ℂ) :
    PolyMatrix p (fun w => restrictGate F (D w)) :=
  ((PolyMatrix.const p Fᴴ).mul h).mul (.const _ _)

omit [DecidableEq A] in
theorem regular_frame (h : PolyMatrix p D) (f : Aligned (D v) F) :
    FractionMatrix p v (fun w => fromFrame F (D w)) := by
  have g : FractionMatrix p v (fun w => (restrictGate F (D w))⁻¹) :=
    FractionAt.inverse (poly_restriction h F) f.unit
  exact (g.mul ((PolyMatrix.const p Fᴴ).fractions v)).mul (h.fractions v)

end Holant.Layout.Compression
