import Holant.ResidualWireFrame
import Holant.ResidualWordSupports

/-!
# A path with two open terminals

Each step is a matrix of slices indexed by all its unused slots.
Successive steps are contracted by ordinary matrix multiplication,
leaving the unused slots independent. The resulting aggregate still
has full support at each terminal.
-/

namespace Holant.Residual.Chain
open Matrix Measurement Classical
open scoped Kronecker
noncomputable section

variable {A B C U W P : Type}

def panel (Z : Matrix (A × B) W ℂ) (w : W) : Matrix A B ℂ :=
  of fun a b => Z (a, b) w

def rows (Z : Matrix (A × B) W ℂ) : Matrix A (B × W) ℂ :=
  of fun a q => Z (a, q.1) q.2

def flip (Z : Matrix (A × B) W ℂ) : Matrix (B × A) W ℂ :=
  of fun p w => Z (p.2, p.1) w

variable [Fintype A] [Fintype B] [Fintype C] [Fintype W] [Fintype U]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

def link (Z : Matrix (A × B) W ℂ) (Y : Matrix (B × C) U ℂ) :
    Matrix (A × C) (W × U) ℂ :=
  of fun p q => (panel Z q.1 * panel Y q.2) p.1 p.2

def Full (Z : Matrix (A × B) W ℂ) := IsUnit (partialLeft (Z * Zᴴ))

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
theorem rows_gram (Z : Matrix (A × B) W ℂ) :
    partialLeft (Z * Zᴴ) = rows Z * (rows Z)ᴴ := by
  ext
  simp [partialLeft, rows, mul_apply, Fintype.sum_prod_type]

omit [Fintype B] [Fintype A] [DecidableEq A] [DecidableEq B] in
theorem flip_gram (Z : Matrix (A × B) W ℂ) :
    flip Z * (flip Z)ᴴ = opposite (Z * Zᴴ) := by
  ext
  rfl

variable {Z : Matrix (A × B) W ℂ} {Y : Matrix (B × C) U ℂ}

omit [DecidableEq B] in
theorem Full.cancel (h : Full Z) {X Y : Matrix P A ℂ}
    (he : ∀ w, X * panel Z w = Y * panel Z w) : X = Y := by
  rw [Full, rows_gram] at h
  have hh : X * rows Z = Y * rows Z := by
    ext p ⟨b, w⟩
    exact congrArg (fun M => M p b) (he w)
  have hc := congrArg (fun M => M * (rows Z)ᴴ * (rows Z * (rows Z)ᴴ)⁻¹) hh
  have hu := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h)
  simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc (rows Z), hu, Matrix.mul_one] using hc

omit [DecidableEq B] in
theorem full_of_cancel (h : ∀ X Y : Sq A, (∀ w, X * panel Z w = Y * panel Z w) → X = Y) :
    Full Z := by
  rw [Full, rows_gram, row_full_iff]
  intro X Y he
  apply h
  intro w
  ext a b
  exact congrArg (fun M => M a (b,w)) he

omit [DecidableEq C] in
theorem Full.link (hz : Full Z) (hy : Full Y) : Full (Chain.link Z Y) := by
  apply full_of_cancel
  intro X N he
  apply hz.cancel
  intro w
  apply hy.cancel
  intro u
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  exact he (w,u)

omit [DecidableEq A] in
theorem Full.other (hz : Full (flip Z)) (hy : Full (flip Y)) : Full (flip (Chain.link Z Y)) := by
  apply full_of_cancel
  intro X N he
  apply hy.cancel
  intro u
  apply hz.cancel
  intro w
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  have hh := he (w,u)
  change X * (panel Z w * panel Y u)ᵀ = N * (panel Z w * panel Y u)ᵀ at hh
  rw [transpose_mul] at hh
  exact hh

theorem transfer (X : Sq A) (Y : Sq B) :
    jointMove (Z * Zᴴ) X Y ↔ ∀ w, X * panel Z w = panel Z w * Yᵀ := by
  have hl (a : A) (b : B) (w : W) :
      ((X ⊗ₖ (1 : Sq B)) * Z) (a,b) w = (X * panel Z w) a b := by
    simp [mul_apply, Fintype.sum_prod_type, one_apply, panel]
  have hr (a : A) (b : B) (w : W) :
      (((1 : Sq A) ⊗ₖ Y) * Z) (a,b) w = (panel Z w * Yᵀ) a b := by
    simp [mul_apply, Fintype.sum_prod_type, one_apply, panel, mul_comm]
  constructor
  · intro hm w
    ext a b
    rw [← hl, ← hr, gram_drop (show (X ⊗ₖ (1 : Sq B)) * (Z * Zᴴ) = _ from hm)]
  · intro hm
    have hh : (X ⊗ₖ (1 : Sq B)) * Z = ((1 : Sq A) ⊗ₖ Y) * Z := by
      ext ⟨a,b⟩ w
      rw [hl, hr, hm]
    rw [jointMove, ← Matrix.mul_assoc, hh, Matrix.mul_assoc]

theorem Full.fixed (hz : Full (flip Z)) (Y : Sq B)
    (he : jointMove (Z * Zᴴ) 1 Y) : Y = 1 := by
  apply hz.cancel
  intro w
  have hh := congrArg Matrix.transpose ((transfer _ _).mp he w)
  rw [Matrix.one_mul, transpose_mul, transpose_transpose] at hh
  rw [Matrix.one_mul]
  exact hh.symm

end
end Holant.Residual.Chain
