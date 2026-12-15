import Holant.ResidualSite

/-!
# Gluing across a full-rank wire

Write each side as a matrix whose columns are indexed by the wire.
An action at either frontier transfers to the other exactly through
one common wire action. No change of coordinates at a spectator is
needed. The entire opposite frontier can realize any wire action.
-/

namespace Holant.Residual
open Matrix Classical Function
open scoped Kronecker
noncomputable section

variable {A B D P : Type} [Fintype A] [Fintype B] [Fintype D] [DecidableEq D]

def ColumnFull (L : Matrix A D ℂ) : Prop := ∃ H : Matrix D A ℂ, H * L = 1

theorem row_full_iff (Z : Matrix D A ℂ) :
    IsUnit (Z * Zᴴ) ↔ Injective (fun X : Sq D => X * Z) := by
  constructor
  · intro hu X Y he
    apply hu.mul_left_inj.mp
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, show X * Z = Y * Z from he]
  · intro hi
    have hh : Injective (LinearMap.mulRight ℂ (Z * Zᴴ)) :=
      fun _ _ he => hi (gram_drop he)
    obtain ⟨H, he⟩ := LinearMap.injective_iff_surjective.mp hh 1
    exact (isUnit_iff_isUnit_det _).mpr (isUnit_det_of_left_inverse (B := H) he)

namespace ColumnFull
variable {L : Matrix A D ℂ} {R : Matrix B D ℂ} (hl : ColumnFull L)

def back := hl.choose

omit [Fintype D] in
theorem left : hl.back * L = 1 := hl.choose_spec

theorem of_marginal (h : IsUnit (Lᵀ * (Lᵀ)ᴴ)) : ColumnFull L := by
  let G := Lᵀ * (Lᵀ)ᴴ
  have he : Lᵀ * ((Lᵀ)ᴴ * G⁻¹) = 1 := by
    rw [← Matrix.mul_assoc]
    exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h)
  refine ⟨((Lᵀ)ᴴ * G⁻¹)ᵀ, ?_⟩
  simpa only [transpose_mul, transpose_transpose, transpose_one] using congrArg Matrix.transpose he

include hl

omit [Fintype B] in
theorem cancel {X Y : Matrix D B ℂ} (h : L * X = L * Y) : X = Y := by
  have he := congrArg (hl.back * ·) h
  simpa only [← Matrix.mul_assoc, hl.left, Matrix.one_mul] using he

omit [Fintype B] in
theorem cancel_transpose {X Y : Matrix B D ℂ} (h : X * Lᵀ = Y * Lᵀ) : X = Y := by
  have he := congrArg (· * hl.backᵀ) h
  simpa only [Matrix.mul_assoc, ← transpose_mul, hl.left, transpose_one, Matrix.mul_one] using he

theorem extends_action (K : Sq D) : ∃ X : Sq A, X * L = L * K :=
  ⟨L * K * hl.back, by rw [Matrix.mul_assoc, hl.left, Matrix.mul_one]⟩

variable (hr : ColumnFull R)
include hr

/-- This is the gluing identity for arbitrary frontier actions. -/
theorem glue (X : Sq A) (Y : Sq B) :
    X * (L * Rᵀ) = (L * Rᵀ) * Yᵀ ↔
      ∃! K : Sq D, X * L = L * K ∧ Y * R = R * Kᵀ := by
  constructor
  · intro h
    let K := Rᵀ * Yᵀ * hr.backᵀ
    have hx : X * L = L * K := by
      have he := congrArg (· * hr.backᵀ) h
      simpa only [K, Matrix.mul_assoc, ← transpose_mul hr.back R, hr.left,
        transpose_one, Matrix.mul_one] using he
    have he : K * Rᵀ = Rᵀ * Yᵀ := by
      apply hl.cancel
      rw [← Matrix.mul_assoc, ← hx, Matrix.mul_assoc, h, Matrix.mul_assoc]
    refine ⟨K, ⟨hx, ?_⟩, fun M hm => hl.cancel (hm.1.symm.trans hx)⟩
    simpa only [transpose_mul, transpose_transpose] using congrArg Matrix.transpose he.symm
  · rintro ⟨K, ⟨hx, hy⟩, _⟩
    have he := congrArg Matrix.transpose hy
    rw [transpose_mul, transpose_mul, transpose_transpose] at he
    rw [← Matrix.mul_assoc, hx, Matrix.mul_assoc, ← he, Matrix.mul_assoc]

theorem whole (X : Sq A) :
    (∃ Y : Sq B, X * (L * Rᵀ) = (L * Rᵀ) * Yᵀ) ↔ ∃ K : Sq D, X * L = L * K := by
  constructor
  · rintro ⟨Y, he⟩
    obtain ⟨K, ⟨hx, _⟩, _⟩ := (hl.glue hr _ _).mp he
    exact ⟨K, hx⟩
  · rintro ⟨K, hx⟩
    obtain ⟨Y, hy⟩ := hr.extends_action Kᵀ
    exact ⟨Y, (hl.glue hr _ _).mpr ⟨K, ⟨hx, hy⟩, fun _ hm => hl.cancel (hm.1.symm.trans hx)⟩⟩

end ColumnFull

namespace Join
variable [Fintype P] [DecidableEq P] [DecidableEq A]

def flatten (L : Matrix (P × A) D ℂ) : Matrix P (A × D) ℂ :=
  of fun p x => L (p, x.1) x.2

omit [DecidableEq P] [DecidableEq D] [Fintype D] in
theorem flatten_action (L : Matrix (P × A) D ℂ) (X : Sq P) (p : P) (a : A) (d : D) :
    (X * flatten L) p (a, d) = ((X ⊗ₖ (1 : Sq A)) * L) (p, a) d := by
  simp [mul_apply, Fintype.sum_prod_type, flatten, one_apply]

omit [DecidableEq P] [DecidableEq D] [Fintype D] in
theorem flatten_eq (L : Matrix (P × A) D ℂ) (X Y : Sq P) :
    X * flatten L = Y * flatten L ↔ (X ⊗ₖ (1 : Sq A)) * L = (Y ⊗ₖ (1 : Sq A)) * L := by
  constructor
  · intro he
    ext ⟨p, a⟩ d
    rw [← flatten_action, ← flatten_action, he]
  · intro he
    ext p ⟨a, d⟩
    rw [flatten_action, flatten_action, he]

variable {L : Matrix (P × A) D ℂ} {R : Matrix B D ℂ}

/-- Full rank is preserved at every unglued slot, with the other
slots on that side grouped in `A`. -/
theorem preserves (hr : ColumnFull R) :
    IsUnit (flatten (L * Rᵀ) * (flatten (L * Rᵀ))ᴴ) ↔
      IsUnit (flatten L * (flatten L)ᴴ) := by
  rw [row_full_iff, row_full_iff]
  constructor
  · intro hi X Y he
    apply hi
    rw [flatten_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (flatten_eq L X Y).mp he]
  · intro hi X Y he
    apply hi
    rw [flatten_eq]
    apply hr.cancel_transpose
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← flatten_eq]
    exact he

omit [DecidableEq D] in
theorem faithful (h : IsUnit (flatten L * (flatten L)ᴴ)) {X Y : Sq P}
    (he : (X ⊗ₖ (1 : Sq A)) * L = (Y ⊗ₖ (1 : Sq A)) * L) : X = Y :=
  (row_full_iff _).mp h ((flatten_eq _ _ _).mpr he)

end Join
end
end Holant.Residual
