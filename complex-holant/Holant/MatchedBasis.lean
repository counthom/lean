import Holant.CodeField

/-!
# Coordinates on the matched part of the unfolded space
-/
open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Unfold
open Classical

variable {I : Type} (d : Parts I)
def loc (x) (i : d.U x) (w : d.W x) : Both d := (⟨x,i⟩,⟨x,w⟩)
def inc (x) (i : d.U x) : Matrix (Both d) (d.W x) ℂ :=
  Matrix.of fun b w => if b = loc d x i w then 1 else 0

def unitAt (x) (i j : d.U x) := inc d x i * (inc d x j)ᵀ

theorem unitAt_apply (x) (i j : d.U x) (b c : Both d) :
    unitAt d x i j b c =
      if c.1 = ⟨x,j⟩ ∧ c.2.1 = x ∧ b = (⟨x,i⟩,c.2) then 1 else 0 := by
  obtain ⟨u,⟨y,w⟩⟩ := c
  by_cases h : y = x
  · subst y
    rw [unitAt,mul_apply,Fintype.sum_eq_single w]
    · simp [inc,loc,ite_and,and_comm]; rfl
    · intro t ht
      simp [inc,loc,Ne.symm ht]
  · have hn (t : d.W x) : (u,⟨y,w⟩) ≠ loc d x j t :=
      fun he => h (congrArg (fun z => z.2.1) he)
    simp [unitAt,mul_apply,inc,h,hn]

theorem matched (x) :
    pl d x ⊗ₖ pr d x = ∑ i, unitAt d x i i := by
  ext b c
  obtain ⟨⟨y,j⟩,w⟩ := c
  rw [Matrix.sum_apply]
  by_cases h : y = x
  · subst y
    rw [Fintype.sum_eq_single j]
    · simp only [pl,pr,kroneckerMap_apply,diagonal_apply,unitAt_apply]
      obtain ⟨u,v⟩ := b
      simp only [Prod.mk.injEq]
      split_ifs <;> simp_all
    · intro i hi
      simp [unitAt_apply,Ne.symm hi]
  · have hn (i : d.U x) : (⟨y,j⟩ : Left d) ≠ ⟨x,i⟩ := fun he => h (congrArg Sigma.fst he)
    simp only [pl,kroneckerMap_apply,diagonal_apply,unitAt_apply,hn,false_and,ite_false,
      Finset.sum_const_zero]
    split <;> simp_all

theorem exchange_eq [Fintype I] :
    exchange d = ∑ x, ∑ i, ∑ j, unitAt d x i j ⊗ₖ unitAt d x j i := by
  ext b c
  obtain ⟨⟨⟨x,j⟩,w⟩,⟨⟨y,i⟩,v⟩⟩ := c
  simp only [Matrix.sum_apply,kroneckerMap_apply]
  rw [Fintype.sum_eq_single x]
  · by_cases h : x = y
    · subst y
      rw [Fintype.sum_eq_single i]
      · rw [Fintype.sum_eq_single j]
        · simp only [exchange,of_apply,unitAt_apply]
          obtain ⟨p,q⟩ := b
          simp only [Prod.mk.injEq]
          split_ifs <;> simp_all
        · intro l hl
          simp [unitAt_apply,Ne.symm hl]
      · intro r hr
        simp [unitAt_apply,Ne.symm hr]
    · have hn (l : d.U x) : (⟨y,i⟩ : Left d) ≠ ⟨x,l⟩ :=
        fun he => h (congrArg Sigma.fst he.symm)
      simp only [exchange,of_apply,unitAt_apply,hn,h,false_and,and_false,ite_false,mul_zero,
        Finset.sum_const_zero]
  · intro z hz
    have hn (l : d.U z) : (⟨x,j⟩ : Left d) ≠ ⟨z,l⟩ :=
      fun he => hz (congrArg Sigma.fst he.symm)
    simp only [unitAt_apply,hn,false_and,ite_false,zero_mul,Finset.sum_const_zero]

variable [Fintype I]
theorem inc_entry (x y) (i : d.U x) (j : d.U y) (w : d.W x) (v : d.W y) :
    ((inc d x i)ᵀ * inc d y j) w v = if loc d x i w = loc d y j v then 1 else 0 := by
  rw [mul_apply,Fintype.sum_eq_single (loc d x i w)]
  · simp [inc]
  · intro b hb
    simp [inc,hb]

theorem inc_same (x i) [DecidableEq (d.W x)] : (inc d x i)ᵀ * inc d x i = 1 := by
  ext w v
  simp [inc_entry,loc,one_apply]

theorem inc_other (x) (i j : d.U x) (h : i ≠ j) : (inc d x i)ᵀ * inc d x j = 0 := by
  ext w v
  simp [inc_entry,loc,h]

theorem inc_off (x y) (i : d.U x) (j : d.U y) (h : x ≠ y) :
    (inc d x i)ᵀ * inc d y j = 0 := by
  ext w v
  have hn : loc d x i w ≠ loc d y j v := fun e => h (congrArg (fun z => z.1.1) e)
  simp [inc_entry,hn]

end Holant.Unfold
