import Holant.Phases

/-!
# Simultaneous changes of physical coordinates

Unitary changes, signed positive diagonal scalings and their composites
are particular cases of the coordinate rule on every table of a list.
-/
open Matrix
open scoped Kronecker
noncomputable section
namespace Holant
open Classical Replica

variable {A : Type}

namespace Change

theorem switch_pair (M N : Sq A) (f f' : Fintype A) (d d' : DecidableEq A) :
    (letI := f; letI := d; Mᵀ * N = 1) → (letI := f'; letI := d'; Mᵀ * N = 1) := by
  cases Subsingleton.elim f f'
  cases Subsingleton.elim d d'
  exact id

def both (M : (s : Site) → Bool → Sq s.ι)
    (p : ∀ s, (M s true)ᵀ * M s false = 1) : Change where
  atSlot I n b := if h : Finite I ∧ Nonempty I then
    M (@Site.mk I n h.1 h.2) b else 1
  pairing I f d n := by
    by_cases h : Nonempty I
    · let r : Site := ⟨I,n⟩
      simp only [dite_eq_left (show Finite I ∧ Nonempty I from ⟨inferInstance,h⟩)]
      exact switch_pair (M r true) (M r false) _ f _ d (p r)
    · have : IsEmpty I := not_nonempty_iff.mp h
      ext i
      exact isEmptyElim i

theorem both_apply (M : (s : Site) → Bool → Sq s.ι) (p)
    [Finite A] [Nonempty A] (n b) :
    (both M p).atSlot A n b = M ⟨A,n⟩ b := by
  simp only [both,dite_eq_left (show Finite A ∧ Nonempty A from ⟨inferInstance,inferInstance⟩)]

def compact (u : GroupU) : Change :=
  both (fun s b => if b then matrices u s else (matrices u s).map star) (by
    intro s
    have hu : (matrices u s)ᴴ * matrices u s = 1 := (u s).property.1
    simpa only [ite_true,ite_false,Bool.false_eq_true,transpose_mul,conjTranspose_transpose,transpose_one] using congrArg transpose hu)

theorem compact_matrix (u : GroupU) (a : Bundle A) : (compact u).matrix a = rho u a := by
  induction a with
  | empty => rfl
  | @atom I n s _ _ => cases s <;> rw [matrix,compact,both_apply] <;> rfl
  | pair a b ha hb => rw [matrix,ha,hb,rho]

def dilate (t : Angles) (r : ℝ) : Change :=
  both (fun s b => diagonal fun i =>
    (↑(Real.exp (r * if b then t s i else -t s i)) : ℂ)) (by
    intro s
    simp only [Bool.false_eq_true,ite_true,ite_false,diagonal_transpose,diagonal_mul_diagonal,
      ← Complex.ofReal_mul,← Real.exp_add,mul_neg,add_neg_cancel,Real.exp_zero,Complex.ofReal_one,
      diagonal_one])

theorem dilate_entry (t : Angles) (r : ℝ) (a : Bundle A) (i j : A) :
    (dilate t r).matrix a i j = if i = j then (↑(Real.exp (r * angle t a i)) : ℂ) else 0 := by
  induction a with
  | empty => simp [angle,matrix,one_apply]
  | @atom I n s _ _ => cases s <;> simp [matrix,dilate,both_apply,angle,diagonal_apply]
  | pair a b ha hb =>
    rw [matrix,kroneckerMap_apply,ha,hb,angle,mul_add,Real.exp_add]
    obtain ⟨i,k⟩ := i
    obtain ⟨j,l⟩ := j
    by_cases h : i = j <;> by_cases e : k = l <;> simp [h,e]

theorem dilate_vec [Fintype A] (t : Angles) (r : ℝ) (a : Bundle A) (v : A → ℂ) (i : A) :
    ((dilate t r).matrix a *ᵥ v) i = ↑(Real.exp (r * angle t a i)) * v i := by
  rw [mulVec,dotProduct,Fintype.sum_eq_single i,dilate_entry,ite_eq_left rfl]
  exact fun j hj => by rw [dilate_entry,ite_eq_right hj.symm,zero_mul]

def comp (g f : Change) : Change :=
  both (fun s b => g.atSlot s.ι s.name b * f.atSlot s.ι s.name b) (by
    intro s
    rw [transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ (g.atSlot _ _ _)ᵀ,
      g.pairing,Matrix.mul_one,f.pairing])

theorem matrix_comp (g f : Change) (a : Bundle A) [inst : Fintype A] :
    (comp g f).matrix a = g.matrix a * f.matrix a := by
  revert inst
  induction a with
  | empty =>
    intro inst
    cases Subsingleton.elim inst (inferInstance : Fintype Unit)
    simp [matrix]
  | @atom I n s _ _ =>
    intro inst
    rw [matrix,comp,both_apply,matrix,matrix]
    have hi : inst = @Fintype.ofFinite I (by infer_instance) := Subsingleton.elim _ _
    subst inst
    rfl
  | @pair I J a b ha hb =>
    intro inst
    let := @Fintype.ofFinite I a.finite
    let := @Fintype.ofFinite J b.finite
    have ht : inst = instFintypeProd I J := Subsingleton.elim _ _
    subst inst
    rw [matrix,matrix,matrix,ha,hb,mul_kronecker_mul]

def table (g : Change) (t : Table) := tab t.slots (g.apply t)
def menu (g : Change) (Γ : Menu) := Γ.map g.table

theorem table_comp (g f : Change) (t : Table) : (comp g f).table t = g.table (f.table t) := by
  rw [table,apply,matrix_comp,← mulVec_mulVec]
  rfl

theorem menu_comp (g f : Change) (Γ : Menu) : (comp g f).menu Γ = g.menu (f.menu Γ) := by
  simp [menu,List.map_map,Function.comp_def,table_comp]

end Change
end Holant
