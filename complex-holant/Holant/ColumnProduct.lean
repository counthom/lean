import Holant.ChartAgreement

/-!
# Multiplication of matrix columns

If each column is a list of matrices, multiply the matrices at the same
word. Two copies of a label projection then implement multiplication on
the image with no choice of orthonormal coordinates.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Replica
open Classical Jets

variable {A B C I Z : Type} {a : Bundle A} {b : Bundle B} {z : Bundle Z}
  {Γ : Menu} {k : Subfield ℂ}

abbrev Library (Z A : Type) := Z × A × A

def item (J : Matrix (Library Z A) B ℂ) (t : Z) (i : B) : Sq A :=
  of fun r s => J (t,r,s) i

variable [Fintype A]

def columnProduct (M : Matrix (Library Z A) B ℂ) (N : Matrix (Library Z A) C ℂ) :
    Matrix (Library Z A) (B × C) ℂ :=
  of fun p q => (item M p.1 q.1 * item N p.1 q.2) p.2.1 p.2.2

omit [Fintype A] in
theorem ConeMap.columns {M : Matrix (Library Z A) B ℂ}
    (h : ConeMap k Γ (z ⊙ₕ ends a) b M) :
    Slices k Γ z (b.dual ⊙ₕ a ⊙ₕ a.dual) (fun t p => item M t p.1 p.2.1 p.2.2) := by
  unfold ConeMap at h
  exact (h.perm ((Bundle.Perm.assoc z (ends a) b.dual).trans
    (.prod (.refl _) (.comm _ _)))).same (fun _ => rfl)

theorem ConeMap.column_product [Fintype Z] {M : Matrix (Library Z A) B ℂ}
    (h : ConeMap k Γ (z ⊙ₕ ends a) b M) (e : CopyCone k Γ z) :
    ConeMap k Γ (z ⊙ₕ ends a) (b ⊙ₕ b) (columnProduct M M) := by
  have p := h.columns.perm (.symm (.assoc b.dual a a.dual))
  have q := h.columns.perm (((Bundle.Perm.assoc b.dual a a.dual).symm.trans
    (.prod (.comm b.dual a) (.refl a.dual))).trans (.assoc a b.dual a.dual))
  have g := ((p.join (b := a) q e).interchange).perm (.comm _ _)
  unfold ConeMap
  rw [Bundle.dual_pair]
  exact ((show InCone k Γ (z ⊙ₕ ends a ⊙ₕ b.dual ⊙ₕ b.dual) _ from g).perm
    (.symm (.assoc _ _ _))).same (fun _ => rfl)

variable [Fintype B] [DecidableEq B] {J : Matrix (Library Z A) B ℂ}

theorem column_copy
    (h : ∀ t i j, item J t i * item J t j = if i = j then item J t i else 0) :
    columnProduct J J = J * Pattern.tensor (Multiplication.copy B ℂ) := by
  ext ⟨t,r,s⟩ ⟨i,j⟩
  rw [columnProduct,of_apply,h]
  by_cases he : i = j
  · subst j
    simp [mul_apply,Pattern.tensor,Multiplication.copy,diagonal_apply,item]
  · simp [mul_apply,Pattern.tensor,Multiplication.copy,diagonal_apply,he,Ne.symm he]

omit [DecidableEq B] in
theorem column_comp (J : Matrix (Library Z A) B ℂ) (L : Matrix B I ℂ) :
    columnProduct (J * L) (J * L) = columnProduct J J * (L ⊗ₖ L) := by
  ext ⟨t,r,s⟩ ⟨i,j⟩
  simp only [columnProduct,item,of_apply,mul_apply,kroneckerMap_apply,Fintype.sum_prod_type,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem ConeMap.copy_of_columns [Fintype Z] {L : Matrix B (Library Z A) ℂ}
    (g : ConeMap k Γ (z ⊙ₕ ends a) (z ⊙ₕ ends a) (J*L)) (e : CopyCone k Γ z)
    (h : ∀ t i j, item J t i * item J t j = if i = j then item J t i else 0) :
    ConeMap k Γ (z ⊙ₕ ends a) ((z ⊙ₕ ends a) ⊙ₕ (z ⊙ₕ ends a))
      (Pattern.change J L (Pattern.tensor (Multiplication.copy B ℂ))) := by
  rw [Pattern.change,← column_copy h,← column_comp]
  exact g.column_product e

end Holant.Replica
