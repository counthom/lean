import Holant.CopyTraces

/-! # The trace identities to second order -/

open Matrix
noncomputable section
namespace Holant.Jets.Multiplication
open Classical

variable {A R : Type} [Fintype A] [DecidableEq A] [CommRing R] {L : Letters A R}

def CrossZero (L : Letters A R) :=
  ∀ i j a b c d, a ≠ b → c ≠ d → L i a b * L j c d = 0

omit [DecidableEq A] in
theorem CrossZero.gram_eq (h : CrossZero L) : gram L = (diagTable L)ᵀ * diagTable L := by
  ext i j
  simp only [gram,trace,diag_apply,mul_apply,transpose_apply,diagTable,of_apply]
  apply Finset.sum_congr rfl
  intro u _
  rw [Fintype.sum_eq_single u]
  exact fun v hv => h i j u v v u (Ne.symm hv) hv

theorem CrossZero.cube_eq (h : CrossZero L) (i : A) :
    cube L i = (diagTable L)ᵀ * column (diagTable L) i * diagTable L := by
  ext k j
  simp only [cube,trace,diag_apply,of_apply]
  conv_rhs => rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro u _
  rw [mul_apply,column,mul_diagonal,transpose_apply,Fintype.sum_eq_single u]
  · rw [mul_apply,Fintype.sum_eq_single u]
    · simp only [diagTable,of_apply]
      ring
    exact fun v hv => h i j u v v u (Ne.symm hv) hv
  intro v hv
  rw [mul_apply,Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro t _
  by_cases ht : u = t
  · subst t
    rw [mul_assoc,h j k _ _ _ _ (Ne.symm hv) hv,mul_zero]
  rw [mul_right_comm,h i k _ _ _ _ ht hv,zero_mul]

theorem CrossZero.improve (h : CrossZero L) {X W : Matrix A A R} (i : A)
    (ht : gram L * X = cube L i) (hw : diagTable L * W = 1) :
    diagTable L * X * W = column (diagTable L) i := by
  rw [h.gram_eq,h.cube_eq,Matrix.mul_assoc,Matrix.mul_assoc] at ht
  have he : IsUnit (diagTable L)ᵀ := (isUnit_iff_isUnit_det _).mpr
    (by rw [det_transpose]; exact isUnit_det_of_right_inverse hw)
  rw [he.mul_left_cancel ht,Matrix.mul_assoc,hw,Matrix.mul_one]

def Small (J : Ideal R) (L : Letters A R) :=
  ∀ i a b, a ≠ b → L i a b ∈ J

theorem improve {J : Ideal R} (h : Small J L)
    {X W : Matrix A A R} (i : A) (ht : gram L * X = cube L i) (hw : diagTable L * W = 1)
    (a b : A) : (diagTable L * X * W - column (diagTable L) i) a b ∈ J^2 := by
  let f := Ideal.Quotient.mk (J^2)
  have he : CrossZero (image f L) := by
    intro i j a b c d hab hcd
    change f (L i a b) * f (L j c d) = 0
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (by
      rw [sq]; exact Ideal.mul_mem_mul (h i a b hab) (h j c d hcd))
  have hs : gram (image f L) * f.mapMatrix X = cube (image f L) i := by
    rw [← gram_image,← cube_image,← map_mul,ht]
    rfl
  have hr : diagTable (image f L) * f.mapMatrix W = 1 := by rw [← diag_image,← map_mul,hw,map_one]
  have hc : f.mapMatrix (column (diagTable L) i) = column (diagTable (image f L)) i := by
    ext a b
    change f (column (diagTable L) i a b) = _
    by_cases hab : a = b <;> simp [column,hab]; rfl
  have hz : f.mapMatrix (diagTable L * X * W - column (diagTable L) i) = 0 := by
    rw [map_sub,map_mul,map_mul,diag_image,hc,he.improve i hs hr,sub_self]
  exact Ideal.Quotient.eq_zero_iff_mem.mp (congrArg (fun M => M a b) hz)

end Holant.Jets.Multiplication
