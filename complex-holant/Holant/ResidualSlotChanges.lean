import Holant.ResidualFlatGluing
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Ordinary slot changes on the two halves of a wire

A change of bases at the sector transforms both sides contragrediently.
It therefore cancels on the joined tree. The atom copy is conjugated
on the common wire. The local movement identities use the unchanged
matrix on the abstract atom.
-/

namespace Holant.Residual.Detector.Flat
open Matrix Module Classical
open scoped Kronecker
noncomputable section

variable {K I J W U V D : Type} [Field K]
  [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]

abbrev BasisChange (W K : Type) [Field K] [Fintype W] [DecidableEq W] := (Matrix W W K)ˣ

def dual (M : BasisChange W K) : BasisChange W K :=
  ⟨M.invᵀ,M.valᵀ,by rw [← transpose_mul,M.val_inv,transpose_one],
    by rw [← transpose_mul,M.inv_val,transpose_one]⟩

def conjugate (M : BasisChange W K) (X : Matrix W W K) := M.val * X * M.inv

theorem conjugate_inv (M : BasisChange W K) (X : Matrix W W K) :
    conjugate M⁻¹ (conjugate M X) = X := by
  change M.inv * (M.val * X * M.inv) * M.val = X
  rw [← Matrix.mul_assoc M.inv,← Matrix.mul_assoc M.inv,M.inv_val,Matrix.one_mul,
    Matrix.mul_assoc,M.inv_val,Matrix.mul_one]

theorem conjugate_injective (M : BasisChange W K) : Function.Injective (conjugate M) :=
  Function.LeftInverse.injective (conjugate_inv M)

theorem conjugate_surjective (M : BasisChange W K) : Function.Surjective (conjugate M) := by
  intro X
  exact ⟨_,by simpa only [inv_inv] using conjugate_inv M⁻¹ X⟩

theorem conjugate_dual (M : BasisChange W K) (X : Matrix W W K) :
    (conjugate M X)ᵀ = conjugate (dual M) Xᵀ := by
  change (M.val * X * M.inv)ᵀ = M.invᵀ * Xᵀ * M.valᵀ
  rw [transpose_mul,transpose_mul,Matrix.mul_assoc]

def change [Fintype D] (A : Realization D W K) (M : BasisChange W K) : Realization D W K where
  repr := (sandwich M.val M.inv).comp A.repr
  injective := (conjugate_injective M).comp A.injective
  mul X Y := by
    change M.val * A.repr (X * Y) * M.inv =
      M.val * A.repr X * M.inv * (M.val * A.repr Y * M.inv)
    rw [A.mul, Matrix.mul_assoc _ M.inv, ← Matrix.mul_assoc M.inv, ← Matrix.mul_assoc M.inv,
      M.inv_val, Matrix.one_mul]
    simp only [Matrix.mul_assoc]

theorem change_space [Fintype D] (A : Realization D W K) (M : BasisChange W K)
    (X : Matrix W W K) :
    entries (conjugate M X) ∈ (change A M).space ↔ entries X ∈ A.space := by
  constructor
  · rintro ⟨Y,hY⟩
    have hh : conjugate M (A.repr Y) = conjugate M X :=
      Matrix.ext fun i j => congrFun hY (i,j)
    exact ⟨Y,congrArg entries (conjugate_injective M hh)⟩
  · rintro ⟨Y,hY⟩
    have hh : A.repr Y = X := Matrix.ext fun i j => congrFun hY (i,j)
    exact ⟨Y,congrArg entries (congrArg (conjugate M) hh)⟩

variable [Fintype I] [DecidableEq I]

def Shift (F G : Matrix U (W × I) K) (M : BasisChange W K) (N : BasisChange U K) : Prop :=
  ∃ T : BasisChange I K, ∀ i, slice G i = N.val * (∑ j, T.val i j • slice F j) * M.inv

variable {F G H : Matrix U (W × I) K} {M M' : BasisChange W K} {N N' : BasisChange U K}

namespace Shift

theorem orbit (h : Shift F G M N) : Orbit F G := ⟨M,N,h⟩

theorem symm (h : Shift F G M N) : Shift G F M⁻¹ N⁻¹ := by
  obtain ⟨T,he⟩ := h
  refine ⟨T⁻¹,fun i => ?_⟩
  have hh (i : I) : N.inv * slice G i * M.val = ∑ j, T.val i j • slice F j := by
    rw [he, ← Matrix.mul_assoc N.inv, ← Matrix.mul_assoc N.inv, N.inv_val,
      Matrix.one_mul, Matrix.mul_assoc, M.inv_val, Matrix.mul_one]
  change slice F i = N.inv * (∑ j, T.inv i j • slice G j) * M.val
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hh,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Matrix.mul_apply, T.inv_val, Matrix.one_apply,
    ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem trans (h : Shift F G M N) (g : Shift G H M' N') : Shift F H (M' * M) (N' * N) := by
  obtain ⟨T,he⟩ := h
  obtain ⟨T',he'⟩ := g
  refine ⟨T' * T,fun i => ?_⟩
  have hm : ∑ j, T'.val i j • slice G j =
      N.val * (∑ j, (T'.val * T.val) i j • slice F j) * M.inv := by
    simp only [he, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_apply, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
  rw [he',hm]
  simp only [Matrix.mul_assoc, Units.val_mul]; rfl

theorem move (h : Shift F G M N) {X : Matrix W W K} {Y : Matrix U U K}
    (hxy : ∀ i, Y * slice F i = slice F i * X) (i) :
    conjugate N Y * slice G i = slice G i * conjugate M X := by
  obtain ⟨T,he⟩ := h
  have hh : Y * (∑ j, T.val i j • slice F j) = (∑ j, T.val i j • slice F j) * X := by
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hxy]
  rw [he,conjugate,conjugate, Matrix.mul_assoc _ N.inv, ← Matrix.mul_assoc N.inv,
    ← Matrix.mul_assoc N.inv, N.inv_val, Matrix.one_mul, Matrix.mul_assoc M.val X,
    ← Matrix.mul_assoc _ M.val, Matrix.mul_assoc _ M.inv, M.inv_val, Matrix.mul_one,
    Matrix.mul_assoc _ Y, ← Matrix.mul_assoc Y, hh]
  simp only [Matrix.mul_assoc]

theorem space_le (h : Shift F G M N) {X : Matrix W W K} (hx : entries X ∈ space F) :
    entries (conjugate M X) ∈ space G := by
  rw [mem_space,square_entries] at hx ⊢
  obtain ⟨Y,hY⟩ := hx
  exact ⟨_,h.move hY⟩

theorem space_iff (h : Shift F G M N) (X : Matrix W W K) :
    entries (conjugate M X) ∈ space G ↔ entries X ∈ space F :=
  ⟨fun hx => by simpa only [conjugate_inv] using h.symm.space_le hx,h.space_le⟩

theorem motion [Fintype D] [DecidableEq D] (h : Shift F G M N)
    {A : Realization D W K} {B : Realization D U K} {T : BasisChange D K}
    (he : Moves F A B T) : Moves G (change A M) (change B N) T :=
  fun X => h.move (he X)

end Shift

theorem Orbit.trans (h : Orbit F G) (g : Orbit G H) : Orbit F H := by
  obtain ⟨M,N,h⟩ := h
  obtain ⟨M',N',g⟩ := g
  exact (Shift.trans (M := M) (N := N) (M' := M') (N' := N') (G := G) h g).orbit

variable [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
  {P Q : Matrix V (W × J) K} {L : BasisChange V K}

theorem Shift.joined (h : Shift F G (dual M) N) (g : Shift P Q M L) :
    Shift (join F P) (join G Q) (dual N) L := by
  obtain ⟨T,hT⟩ := h
  obtain ⟨S,hS⟩ := g
  let R : BasisChange (I × J) K := ⟨T.val ⊗ₖ S.val,T.inv ⊗ₖ S.inv,
    by rw [← mul_kronecker_mul,T.val_inv,S.val_inv,one_kronecker_one],
    by rw [← mul_kronecker_mul,T.inv_val,S.inv_val,one_kronecker_one]⟩
  refine ⟨R,fun ⟨i,j⟩ => ?_⟩
  let X := ∑ a, T.val i a • slice F a
  let Y := ∑ b, S.val j b • slice P b
  have hh : ∑ p, R.val (i,j) p • slice (join F P) p = Y * Xᵀ := by
    rw [Fintype.sum_prod_type]
    simp only [R,X,Y,kronecker_apply,slice_join,transpose_sum,transpose_smul,Matrix.mul_sum,
      Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum,smul_smul]
  rw [slice_join,hS,hT,hh]
  change L.val * Y * M.inv * (N.val * X * M.valᵀ)ᵀ = L.val * (Y * Xᵀ) * N.valᵀ
  rw [transpose_mul,transpose_transpose,transpose_mul,← Matrix.mul_assoc _ M.val,
    Matrix.mul_assoc _ M.inv,M.inv_val,Matrix.mul_one]
  simp only [Matrix.mul_assoc]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem across_mem (X : Matrix W W K) : entries X ∈ across F P ↔
    entries X ∈ space P ∧ entries Xᵀ ∈ space F := by
  rw [across,Submodule.mem_inf]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨x,hx,he⟩
    have hh : x = entries Xᵀ := flip_injective (by rw [he,flip_apply,transpose_transpose])
    exact hh ▸ hx
  · exact fun hx => ⟨_,hx,by rw [flip_apply,transpose_transpose]⟩

theorem Shift.across_space [Fintype D] (h : Shift F G (dual M) N) (g : Shift P Q M L)
    {A : Realization D W K} (ha : A.space = across F P) : (change A M).space = across G Q := by
  ext x
  obtain ⟨X,hX⟩ := conjugate_surjective M (square x)
  have he : x = entries (conjugate M X) := congrArg entries hX.symm
  rw [he,change_space,ha,across_mem,across_mem,conjugate_dual,h.space_iff,g.space_iff]

end
end Holant.Residual.Detector.Flat
