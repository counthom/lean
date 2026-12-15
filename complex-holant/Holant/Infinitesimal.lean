import Holant.Phases

/-!
# Signed one-site observables

The derivative applies a matrix to one positive slot, or its negative
transpose to one negative slot, summed over all positions. This makes
the balance equations linear in the observable and polynomial in the
table and its conjugate.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Replica
open Classical

variable {A : Type}

def localSum (M : ArrayM) : {A : Type} → Bundle A → Sq A
  | _, .empty => 0
  | _, @Bundle.atom I n true _ _ => M ⟨I,n⟩
  | _, @Bundle.atom I n false _ _ => -(M ⟨I,n⟩)ᵀ
  | _, .pair a b => localSum M a ⊗ₖ 1 + 1 ⊗ₖ localSum M b

theorem localSum_add (a : Bundle A) (M N : ArrayM) (z : ℂ) :
    localSum (M + z • N) a = localSum M a + z • localSum N a := by
  induction a with
  | empty => simp [localSum]
  | @atom I n s _ _ =>
    cases s <;> ext <;> simp [localSum,add_comm]
  | pair a b ha hb =>
    rw [localSum,ha,hb,localSum,localSum]
    ext
    simp
    ring

def localDiag (t : Angles) : ArrayM := fun s => diagonal (fun i => (t s i : ℂ))
def rotate (u : GroupU) (M : ArrayM) : ArrayM :=
  fun s => (matrices u s)ᴴ * M s * matrices u s

theorem localSum_diag (a : Bundle A) (t : Angles) (i j : A) :
    localSum (localDiag t) a i j = if i = j then (angle t a i : ℂ) else 0 := by
  induction a with
  | empty => simp [angle,localSum]
  | @atom I n s _ _ =>
    cases s <;> by_cases he : i = j <;> simp [localSum,angle,localDiag,he]
  | pair a b ha hb =>
    rw [localSum,Matrix.add_apply,kroneckerMap_apply,kroneckerMap_apply,ha,hb,angle]
    obtain ⟨i,k⟩ := i
    obtain ⟨j,l⟩ := j
    by_cases h : i = j <;> by_cases e : k = l <;> simp [h,e,one_apply]

theorem localSum_rotate (a : Bundle A) (u : GroupU) (M : ArrayM) [inst : Fintype A] :
    localSum (rotate u M) a = (rho u a)ᴴ * localSum M a * rho u a := by
  revert inst
  induction a with
  | empty => intros; simp [localSum]
  | @atom I n s _ _ =>
    intro inst
    let r : Site := ⟨I,n⟩
    have e : inst = @Fintype.ofFinite _ r.finite := Subsingleton.elim _ _
    subst inst
    let : Fintype r.ι := @Fintype.ofFinite _ r.finite
    cases s
    · change -((matrices u r)ᴴ * M r * matrices u r)ᵀ =
        ((matrices u r).map star)ᴴ * (-(M r)ᵀ) * (matrices u r).map star
      rw [transpose_mul,transpose_mul,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc]
      have he : ((matrices u r).map star)ᴴ = (matrices u r)ᵀ := by ext; simp
      rw [he]
      rfl
    · rfl
  | @pair I J a b ha hb =>
    intro inst
    let := @Fintype.ofFinite I a.finite
    let := @Fintype.ofFinite J b.finite
    have ht : inst = instFintypeProd I J := Subsingleton.elim _ _
    subst inst
    have e (A : Type) [Fintype A] (c : Bundle A) : (rho u c)ᴴ * rho u c = 1 :=
      (rho_unit u c).1
    rw [localSum,ha,hb,localSum,rho,conjTranspose_kronecker,Matrix.mul_add,Matrix.add_mul,
      ← mul_kronecker_mul,← mul_kronecker_mul,← mul_kronecker_mul,← mul_kronecker_mul,
      Matrix.mul_one,Matrix.mul_one,e,e]

theorem rotate_surj (M : ArrayM) (hm : ∀ s, (M s).IsHermitian) :
    ∃ (u : GroupU) (t : Angles), rotate u (localDiag t) = M := by
  let U : GroupU := fun s => (hm s).eigenvectorUnitary
  refine ⟨U⁻¹,fun s => (hm s).eigenvalues,funext fun s => ?_⟩
  change (matrices U s)ᴴᴴ * diagonal (fun i => ((hm s).eigenvalues i : ℂ)) *
    (matrices U s)ᴴ = M s
  rw [conjTranspose_conjTranspose]
  exact (hm s).spectral_theorem.symm

end Holant.Replica
