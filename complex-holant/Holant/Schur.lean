import Holant.WireProjection

/-!
# Unitary intertwiners are linear combinations of physical permutations

Use column blocks of the projection onto permutation matrices. Each
block is a function of its monomial, so intertwines by the preceding
polynomial test. Applying the resulting relation to identity proves the
claim simultaneously for arbitrary numbers and dimensions of types.
-/

open Matrix
noncomputable section
namespace Holant.Replica
open Classical

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  {a : Bundle A} {b : Bundle B} {c : Bundle C}

def column (a : Bundle A) (b : Bundle B) (s j : B) : Sq A :=
  Matrix.of fun i l => project a b (Matrix.single l s 1) i j

theorem column_perm {e : A ≃ C} (he : a.Perm c e) (b : Bundle B) (s j : B) (i l : A) :
    column c b s j (e i) (e l) = column a b s j i l := by
  have hw : Matrix.single (e l) s (1:ℂ) = changeRows e (Matrix.single l s 1) := by
    ext x y
    simp [single_apply,changeRows,Equiv.eq_symm_apply]
  rw [column,of_apply,hw,project_rows he]
  simp only [column,of_apply,changeRows,submatrix_apply,Equiv.symm_apply_apply,id_eq]

def DefinedAt (b : Bundle B) (s j : B) (m : Multiset Cell) (v : ℂ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (a : Bundle A) (i l : A),
    Plain a ∧ bag a i l = m ∧ column a b s j i l = v

def byBag (b : Bundle B) (s j : B) (m : Multiset Cell) : ℂ :=
  if h : ∃ v, DefinedAt b s j m v then h.choose else 0

theorem byBag_apply (ha : Plain a) (b : Bundle B) (s j : B) (i l : A) :
    byBag b s j (bag a i l) = column a b s j i l := by
  have h : ∃ v, DefinedAt b s j (bag a i l) v :=
    ⟨_,A,inferInstance,a,i,l,ha,rfl,rfl⟩
  rw [byBag,dite_eq_left h]
  obtain ⟨C,_,c,r,t,hc,he,hv⟩ := h.choose_spec
  obtain ⟨e,he,hr,ht⟩ := matched_bag hc ha he
  rw [← hv,← hr,← ht,column_perm he]

theorem project_entry (a : Bundle A) (b : Bundle B) (X : Matrix A B ℂ) (i : A) (j : B) :
    project a b X i j = ∑ s, ∑ l, column a b s j i l * X l s := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  conv_rhs => rw [Finset.sum_comm]
  simp only [map_sum,Matrix.sum_apply,column,of_apply]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun s _ => ?_
  have h : Matrix.single l s (X l s) = X l s • Matrix.single l s (1:ℂ) := by
    rw [smul_single,smul_eq_mul,mul_one]
  rw [h,map_smul,Matrix.smul_apply,smul_eq_mul,mul_comm]

theorem Intertwines.project {T : Matrix A B ℂ} (h : Intertwines a b T)
    (ha : Plain a) (hb : Plain b) (c : Bundle C) (X : Matrix B C ℂ) :
    Replica.project a c (T * X) = T * Replica.project b c X := by
  ext i j
  rw [project_entry,mul_apply]
  simp only [mul_apply,project_entry,Finset.mul_sum]
  rw [Finset.sum_comm (f := fun l s => ∑ r, T i l * (column b c s j l r * X r s))]
  refine Finset.sum_congr rfl fun s _ => ?_
  have he := h.test (byBag c s j) (byBag_apply ha c s j) (byBag_apply hb c s j)
  have he' := congrArg (fun M => (M * X) i s) he
  rw [Matrix.mul_assoc,Matrix.mul_assoc] at he'
  simpa only [mul_apply,Finset.mul_sum] using he'

theorem Intertwines.wiring {T : Matrix A B ℂ} (h : Intertwines a b T)
    (ha : Plain a) (hb : Plain b) : T ∈ Wiring a b := by
  have he : Replica.project b b 1 = 1 := project_unique (Wiring.one b) (fun _ _ => rfl)
  have hh := h.project ha hb b 1
  rw [he,Matrix.mul_one] at hh
  exact hh ▸ project_mem a b T

end Holant.Replica
