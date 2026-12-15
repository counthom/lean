import Holant.Agreement

/-!
# Realigning the limiting projection

The support of this Hermitian matrix is exactly sector equality. We give
a right inverse on each pair of matched minimal projections. No choice
of eigenbasis has to be realized as a gate.
-/
open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Holant
open Classical

variable {A B I : Type}

theorem realigned_outer (X Y : Sq A) : realigned (outer X Y) = X ⊗ₖ Yᴴ := rfl
theorem realigned_sum [Fintype I] (T : I → Sq (A × A)) :
    realigned (∑ i, T i) = ∑ i, realigned (T i) := by
  ext ⟨i,j⟩ ⟨r,s⟩
  simp only [realigned_entry, Matrix.sum_apply]

theorem realigned_scale (z : ℂ) (T : Sq (A × A)) :
    realigned (z • T) = z • realigned T := rfl

theorem realigned_herm {T : Sq (A × A)} (h : StarPreserving star T) :
    (realigned T).IsHermitian := Matrix.ext ((realign_hermitian_iff _ _).mpr h)

variable [Fintype A] [Fintype B] [Fintype I] [DecidableEq A] [DecidableEq B]
  {F : I → Matrix B A ℂ} {P : Sq A} {Q : Sq B} {d : SectorAtoms F P Q}

namespace Coordinates

variable (c : Coordinates d)

theorem realigned_top : realigned c.top =
    ∑ x, ∑ i, ∑ j, (c.z x)⁻¹ • (c.v x i j ⊗ₖ c.v x j i) := by
  simp only [top,realigned_sum,realigned_scale,realigned_outer,c.v_adj]

theorem realigned_top_herm : (realigned c.top).IsHermitian := by
  rw [c.realigned_top]
  unfold IsHermitian
  simp only [conjTranspose_sum,conjTranspose_smul,star_inv₀,conj_of_pos (c.z_pos _),
    conjTranspose_kronecker,c.v_adj]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem realigned_fixes : agreement d.e * realigned c.top = realigned c.top := by
  rw [c.realigned_top]
  have hv (x i j) : d.e x * c.v x i j = c.v x i j :=
    under_trans (d.ep _ _) (c.v_support x i j).1
  have hw (x i j) : agreement d.e * (c.v x i j ⊗ₖ c.v x j i) =
      c.v x i j ⊗ₖ c.v x j i :=
    under_trans (d.sectors.agreement_mul x) (by simp only [← mul_kronecker_mul,SectorAtoms.sectors,hv])
  simp only [Matrix.mul_sum,Matrix.mul_smul,hw]

theorem v_left (x i j) : c.v x i j * c.left x j = c.left x i * c.D x := by
  rw [v,Matrix.mul_assoc,(c.frameL _ _).eq,Matrix.mul_one]

theorem v_left_zero (x y i j k) (h : (⟨x,j⟩ : Sigma d.S) ≠ ⟨y,k⟩) :
    c.v x i j * c.left y k = 0 := by
  rw [v,Matrix.mul_assoc,c.orthL _ _ _ _ h,Matrix.mul_zero]

/-- On the two copies the shared indices are exchanged. -/
theorem realigned_pair (x i j) :
    realigned c.top * (c.left x j ⊗ₖ c.left x i) =
      (c.z x)⁻¹ • ((c.left x i * c.D x) ⊗ₖ (c.left x j * c.D x)) := by
  rw [c.realigned_top,Matrix.sum_mul,Fintype.sum_eq_single x]
  · rw [Matrix.sum_mul,Fintype.sum_eq_single i]
    · rw [Matrix.sum_mul,Fintype.sum_eq_single j]
      · rw [Matrix.smul_mul,← mul_kronecker_mul,c.v_left,c.v_left]
      · intro l h
        rw [Matrix.smul_mul,← mul_kronecker_mul,c.v_left_zero _ _ _ _ _ (by simpa using h),
          zero_kronecker,smul_zero]
    · intro r hr
      rw [Matrix.sum_mul]
      exact Finset.sum_eq_zero fun l _ => by
        rw [Matrix.smul_mul,← mul_kronecker_mul,
          c.v_left_zero x x l r i (by simpa using hr),kronecker_zero,smul_zero]
  · intro y hy
    simp only [Matrix.sum_mul,Matrix.smul_mul,← mul_kronecker_mul]
    exact Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun l _ => by
      rw [c.v_left_zero y x r l j (by simp [hy]),zero_kronecker,smul_zero]

def invertPair (x : d.X) (i j : d.S x) : Sq (A × A) :=
  c.z x • ((c.left x j ⊗ₖ c.left x i) *
    (((c.D x)⁻¹ * (c.left x i)ᴴ) ⊗ₖ ((c.D x)⁻¹ * (c.left x j)ᴴ)))

theorem invertPair_eq (x i j) :
    realigned c.top * c.invertPair x i j = d.p x i ⊗ₖ d.p x j := by
  rw [invertPair,Matrix.mul_smul,← Matrix.mul_assoc,c.realigned_pair,
    Matrix.smul_mul,smul_smul,mul_inv_cancel₀ (c.z_pos x).ne',one_smul,← mul_kronecker_mul]
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc (c.D x),pd_mul_inv (c.D_pos x),Matrix.one_mul,c.lproj]

theorem realigned_support : SupportProjection (realigned c.top) (agreement d.e) := by
  have hp := d.sectors.agreement_proj d.e_herm
  refine ⟨hp.herm,hp.idem,c.realigned_fixes, ∑ x, ∑ i, ∑ j, c.invertPair x i j, ?_⟩
  simp only [Matrix.mul_sum,c.invertPair_eq,agreement,SectorAtoms.e,sum_kron,kron_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

include c in
theorem expose_agreement {k : Subfield ℂ} [IsAlgClosed k] {Γ : Menu} {a : Bundle A}
    (hg : Γ.over k) (h : Has k Γ (ends a) (gramOp F)) :
    ∃ Δ, Extends k Γ Δ ∧ Has k Δ (a ⊙ₕ a) (agreement d.e) ∧ ∀ x, Over k (d.e x) := by
  have e := c.expose hg h
  have u : Has k (arrow (ends a) (ends a) c.top :: Γ) (ends a) c.top := .named List.mem_cons_self
  have f := Extends.supportOf e.over u.realign c.realigned_top_herm c.realigned_support
  have v : Has k (arrow (a ⊙ₕ a) (a ⊙ₕ a) (agreement d.e) :: arrow (ends a) (ends a) c.top :: Γ) (a ⊙ₕ a) (agreement d.e) :=
    .named List.mem_cons_self
  exact ⟨_, e.trans f,v,d.sectors.over (v.over f.over)⟩

end Coordinates
end Holant
