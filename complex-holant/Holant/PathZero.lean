import Holant.PathSplit

/-! # The empty string has the identity transport on every sector -/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Layout.Path
open Classical Replica Residual

variable {k : Subfield ℂ} {Γ : Menu} {p : Point}

def strand (P : Type) [DecidableEq P] : Matrix (P × Unit) P ℂ :=
  of fun r j => (1 : Sq P) r.1 j

def empty (w : Has k Γ p.w 1) : Line k Γ p p where
  A := Unit
  a := .empty
  Z := Unit
  z := .empty
  labels := Alphabet.empty
  M _ := strand p.A
  expose := by
    have e := (Bundle.Perm.unit p.w).symm.prod (.refl p.w.dual)
    have g := (Bundle.Perm.unit ((p.w ⊙ₕ .empty) ⊙ₕ p.w.dual)).symm.trans (.comm _ _)
    exact ((actual w).perm (e.trans g)).same (fun _ => rfl)

theorem strand_left (P : Type) [Fintype P] [DecidableEq P] :
    IsUnit (Join.flatten (strand P) * (Join.flatten (strand P))ᴴ) := by
  have he : Join.flatten (strand P) * (Join.flatten (strand P))ᴴ = 1 := by
    ext i j
    by_cases h : i = j <;> simp [h, mul_apply,Join.flatten,strand,Fintype.sum_prod_type,one_apply]
  rw [he]
  exact isUnit_one

theorem strand_right (P : Type) [Fintype P] [DecidableEq P] : ColumnFull (strand P) := by
  refine ⟨(strand P)ᵀ,?_⟩
  ext i j
  by_cases h : j = i <;> simp [h,eq_comm (a := i) (b := j),mul_apply,strand,Fintype.sum_prod_type,one_apply]

def start (w : Has k Γ p.w 1) (s : p.S) : (empty w).Entry s s where
  label := ()
  B := Unit
  F := (1 : Sq Unit)
  frame := by change Frame (1 : Sq Unit); rw [frame_iff]; simp
  L := strand (p.V s)
  left := strand_left _
  right := strand_right _
  eq := by
    change strand p.A * p.E s = (p.E s ⊗ₖ (1 : Sq Unit)) * strand (p.V s)
    ext x y
    simp [strand,mul_apply,Fintype.sum_prod_type,one_apply,kroneckerMap_apply]

theorem start_link (w : Has k Γ p.w 1) (s : p.S) : (start w s).link = Eq := by
  funext X Y
  apply propext
  change Join.Carries (strand (p.V s)) X Y ↔ X = Y
  have he : Join.Carries (strand (p.V s)) X X := by
    unfold Join.Carries
    ext i j
    simp [mul_apply,Fintype.sum_prod_type,kroneckerMap_apply,strand,one_apply]
  exact ⟨fun h => (strand_right _).cancel (he.symm.trans h),fun h => h ▸ he⟩

end Holant.Layout.Path
