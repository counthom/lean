import Holant.Schur
import Holant.WireMaps

/-!
# Compact action on signed ports

The action on negative slots uses conjugate coordinates. It preserves
the bilinear wire and the Hilbert metric on each bundle.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Replica
open Classical

variable {A B C I : Type} {a : Bundle A} {b : Bundle B}

def rho (g : GroupU) : {A : Type} → Bundle A → Sq A
  | _, .empty => 1
  | _, @Bundle.atom I n true _ _ => matrices g ⟨I,n⟩
  | _, @Bundle.atom I n false _ _ => (matrices g ⟨I,n⟩).map star
  | _, .pair a b => rho g a ⊗ₖ rho g b

theorem rho_plain (g : GroupU) (ha : Plain a) : rho g a = tensor (matrices g) a := by
  induction a with
  | empty => rfl
  | @atom I n s _ _ =>
    have : s = true := ha
    subst s
    rfl
  | pair a b ha' hb' => rw [rho,tensor,ha' ha.1,hb' ha.2]

theorem rho_dual (g : GroupU) (a : Bundle A) : rho g a.dual = (rho g a).map star := by
  induction a with
  | empty => ext; simp [Bundle.dual,rho,one_apply]
  | @atom I n s _ _ => cases s <;> ext <;> simp [Bundle.dual,rho]
  | pair a b ha hb =>
    rw [Bundle.dual_pair,rho,rho,ha,hb]
    ext
    simp

theorem rho_one0 (a : Bundle A) : rho 1 a = 1 := by
  induction a with
  | empty => ext; simp [rho,one_apply]
  | @atom I n s _ _ =>
    cases s
    · change (1 : Sq I).map star = 1
      ext i j
      simp [one_apply]
    · rfl
  | pair a b ha hb =>
    rw [rho,ha,hb,one_kronecker_one]
    ext i j
    simp [one_apply]

theorem rho_one [inst : DecidableEq A] (a : Bundle A) : rho 1 a = 1 := by
  cases Subsingleton.elim inst (Classical.typeDecidableEq A)
  exact rho_one0 a

theorem rho_mul (g h : GroupU) (a : Bundle A) [inst : Fintype A] :
    rho (g*h) a = rho g a * rho h a := by
  revert inst
  induction a with
  | empty =>
    intro inst
    cases Subsingleton.elim inst (inferInstance : Fintype Unit)
    simp [rho]
  | @atom I n s _ _ =>
    intro inst
    let r : Site := ⟨I,n⟩
    have e : inst = @Fintype.ofFinite _ r.finite := Subsingleton.elim _ _
    subst inst
    let : Fintype r.ι := @Fintype.ofFinite _ r.finite
    cases s
    · change (matrices g r * matrices h r).map star =
        (matrices g r).map star * (matrices h r).map star
      ext i j
      simp [mul_apply]
    · rfl
  | @pair I J a b ha hb =>
    intro inst
    let := @Fintype.ofFinite I a.finite
    let := @Fintype.ofFinite J b.finite
    have ht : inst = instFintypeProd I J := Subsingleton.elim _ _
    subst inst
    rw [rho,rho,rho,ha,hb,mul_kronecker_mul]

theorem rho_inv (g : GroupU) (a : Bundle A) : rho g⁻¹ a = (rho g a)ᴴ := by
  induction a with
  | empty => simp [rho]
  | @atom I n s _ _ =>
    cases s <;> ext i j <;> simp [rho,matrices,star_eq_conjTranspose]
  | pair a b ha hb => rw [rho,rho,ha,hb,conjTranspose_kronecker]

theorem rho_unit [Fintype A] [DecidableEq A] (g : GroupU) (a : Bundle A) :
    rho g a ∈ unitary (Sq A) := by
  rw [Unitary.mem_iff,star_eq_conjTranspose,← rho_inv,← rho_mul,← rho_mul,inv_mul_cancel,
    mul_inv_cancel,rho_one]
  exact ⟨rfl,rfl⟩

theorem rho_perm {e : A ≃ B} (h : a.Perm b e) (g : GroupU) (i j : A) :
    rho g b (e i) (e j) = rho g a i j := by
  induction h with
  | refl => rfl
  | comm => exact mul_comm _ _
  | assoc => exact (mul_assoc _ _ _).symm
  | unit => simp [rho]
  | @symm _ _ _ _ e _ ih => simpa using (ih (e.symm i) (e.symm j)).symm
  | trans _ _ ih ig => exact (ig _ _).trans (ih _ _)
  | prod _ _ ih ig => exact congrArg₂ (· * ·) (ih _ _) (ig _ _)

def Fixed [Fintype A] (a : Bundle A) (v : A → ℂ) : Prop :=
  ∀ g : GroupU, rho g a *ᵥ v = v

theorem Fixed.perm [Fintype A] [Fintype B] {e : A ≃ B} {x : A → ℂ}
    (h : Fixed a x) (p : a.Perm b e) : Fixed b (fun j => x (e.symm j)) := by
  intro g
  funext j
  refine Eq.trans ?_ (congrFun (h g) (e.symm j))
  simp only [mulVec,dotProduct]
  exact Fintype.sum_equiv e.symm _ _ fun k => by simp [rho_perm p.symm]

theorem Fixed.intertwines [Fintype A] [Fintype B] {T : Matrix A B ℂ}
    (ha : Plain a) (hb : Plain b)
    (h : Fixed (a ⊙ₕ b.dual) (fun z => T z.1 z.2)) :
    Intertwines a b T := by
  intro g
  have he : rho g a * T * (rho g b)ᴴ = T := by
    ext i j
    have hu := congrFun (h g) (i,j)
    rw [rho,rho_dual] at hu
    simp only [mulVec,dotProduct,Fintype.sum_prod_type,kroneckerMap_apply,map_apply] at hu
    rw [Matrix.mul_assoc]
    simp only [mul_apply,conjTranspose_apply,Finset.mul_sum]
    simpa only [mul_assoc,mul_comm,mul_left_comm] using hu
  rw [← rho_plain g ha,← rho_plain g hb]
  have hu : (rho g b)ᴴ * rho g b = 1 := (rho_unit g b).1
  calc
    _ = rho g a * T * (rho g b)ᴴ * rho g b := by rw [Matrix.mul_assoc,hu,Matrix.mul_one]
    _ = _ := by rw [he]

end Holant.Replica
