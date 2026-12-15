import Holant.ResidualMatching

/-!
# Changing basis independently at all slots

The full change of coordinates is the literal product of the local
matrix entries. It intertwines any individual matrix acting on one
axis with the corresponding matrix in the new coordinates.
-/

namespace Holant.Residual
open Matrix Classical Function
noncomputable section

variable {I : Type} {V W U : I → Type} [Fintype I]

def across (L : ∀ i, Matrix (V i) (W i) ℂ) : Matrix (∀ i, V i) (∀ i, W i) ℂ :=
  of fun x y => ∏ i, L i (x i) (y i)

theorem across_transpose (L : ∀ i, Matrix (V i) (W i) ℂ) :
    (across L)ᵀ = across (fun i => (L i)ᵀ) := rfl

theorem across_adjoint (L : ∀ i, Matrix (V i) (W i) ℂ) :
    (across L)ᴴ = across (fun i => (L i)ᴴ) := by
  ext
  simp [across]

variable [DecidableEq I]

theorem across_mul [∀ i, Fintype (W i)] (L : ∀ i, Matrix (V i) (W i) ℂ)
    (R : ∀ i, Matrix (W i) (U i) ℂ) :
    across L * across R = across (fun i => L i * R i) := by
  ext x y
  simp only [across, of_apply, mul_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i z => L i (x i) z * R i z (y i))).symm

theorem axis_transpose (i : I) (X : Sq (V i)) : (axis i X)ᵀ = axis i Xᵀ := by
  ext x y
  have he : x = update y i (x i) ↔ y = update x i (y i) := by
    constructor
    · intro h
      rw [h, update_idem, update_eq_self]
    · intro h
      rw [h, update_idem, update_eq_self]
  simp only [transpose_apply, axis, of_apply, he]
  split_ifs <;> rfl

theorem axis_across [∀ i, Fintype (V i)] (L : ∀ i, Matrix (V i) (W i) ℂ)
    (i : I) (X : Sq (V i)) (x : ∀ i, V i) (y : ∀ i, W i) :
    (axis i X * across L) x y =
      (X * L i) (x i) (y i) * ∏ j ∈ Finset.univ.erase i, L j (x j) (y j) := by
  change (axis i X *ᵥ (fun z => across L z y)) x = _
  rw [axis_action, mul_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  simp only [across, of_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), update_self, mul_assoc]
  congr 1
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [update_of_ne (Finset.mem_erase.mp hj).1]

variable [∀ i, Fintype (V i)] [∀ i, Fintype (W i)]

omit [∀ i, Fintype (V i)] in
theorem across_axis (L : ∀ i, Matrix (V i) (W i) ℂ)
    (i : I) (Y : Sq (W i)) (x : ∀ i, V i) (y : ∀ i, W i) :
    (across L * axis i Y) x y =
      (L i * Y) (x i) (y i) * ∏ j ∈ Finset.univ.erase i, L j (x j) (y j) := by
  change (across L * axis i Y)ᵀ y x = _
  rw [transpose_mul, axis_transpose, across_transpose, axis_across, ← transpose_mul]
  rfl

theorem intertwine_across (L : ∀ i, Matrix (V i) (W i) ℂ)
    {i : I} {X : Sq (V i)} {Y : Sq (W i)} (h : X * L i = L i * Y) :
    axis i X * across L = across L * axis i Y := by
  ext
  rw [axis_across, across_axis, h]

variable [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (W i)]

omit [DecidableEq I] [∀ i, Fintype (V i)] in
theorem across_one : across (fun i => (1 : Sq (V i))) = 1 := by
  ext x y
  by_cases h : x = y
  · subst y; simp [across]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [Matrix.one_apply_ne h, across, of_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

omit [∀ i, DecidableEq (V i)] [∀ i, Fintype (W i)] in
theorem across_frame {L : ∀ i, Matrix (V i) (W i) ℂ} (h : ∀ i, Frame (L i)) : Frame (across L) := by
  apply frame_criterion
  rw [across_adjoint, across_mul]
  simp only [fun i => (h i).eq, across_one]

omit [∀ i, DecidableEq (W i)] [∀ i, Fintype (V i)] in
theorem across_full {L : ∀ i, Matrix (V i) (W i) ℂ} (h : ∀ i, L i * (L i)ᴴ = 1) :
    across L * (across L)ᴴ = 1 := by
  rw [across_adjoint, across_mul]
  simp only [h, across_one]

theorem moves_across {L : ∀ i, Matrix (V i) (W i) ℂ} (hf : ∀ i, Frame (L i))
    (hu : ∀ i, L i * (L i)ᴴ = 1) {v : (∀ i, V i) → ℂ}
    {i j : I} {X : Sq (V i)} {Y : Sq (V j)} {M : Sq (W i)} {N : Sq (W j)}
    (hm : X * L i = L i * M) (hn : Y * L j = L j * N) (h : Moves v i j X Y) :
    Moves ((across L)ᴴ *ᵥ v) i j M N := by
  apply (across_frame hf).inj
  conv_lhs =>
    rw [mulVec_mulVec, ← intertwine_across L hm, ← mulVec_mulVec]
    rhs; rw [mulVec_mulVec, across_full hu, one_mulVec]
  conv_rhs =>
    rw [mulVec_mulVec, ← intertwine_across L hn, ← mulVec_mulVec]
    rhs; rw [mulVec_mulVec, across_full hu, one_mulVec]
  exact h

end
end Holant.Residual
