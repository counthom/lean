import Holant.Changes
import Holant.Super

/-!
# Covariance of signed tensor operations

The bilinear pairing cancels inverse transpose changes under both
cross-contractions and self-contractions.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Change
open Classical

variable {A B I : Type} {a : Bundle A} {b : Bundle B}

theorem dual (g : Change) (a : Bundle A) [f : Fintype A] [d : DecidableEq A] :
    (g.matrix a)ᵀ * g.matrix a.dual = 1 := by
  revert f d
  induction a with
  | empty =>
    intro f d
    cases Subsingleton.elim f (inferInstance : Fintype Unit)
    cases Subsingleton.elim d (inferInstance : DecidableEq Unit)
    simp [matrix,Bundle.dual]
    ext; simp [one_apply]
  | @atom I n s _ _ =>
    intro f d
    cases s
    · have h := congrArg transpose (g.pairing I n)
      rw [transpose_mul,transpose_transpose,transpose_one] at h
      exact h
    · exact g.pairing I n
  | @pair I J a b ha hb =>
    intro f d
    let := @Fintype.ofFinite I a.finite
    let := @Fintype.ofFinite J b.finite
    cases Subsingleton.elim f (instFintypeProd I J)
    cases Subsingleton.elim d (inferInstance : DecidableEq (I × J))
    rw [Bundle.dual_pair,matrix,matrix,← kroneckerMap_transpose,← mul_kronecker_mul,
      ha,hb,one_kronecker_one]
    ext; simp [one_apply]

theorem cancel (g : Change) (a : Bundle A) [Fintype A] [DecidableEq A] :
    (g.matrix a.dual)ᵀ * g.matrix a = 1 := by
  simpa only [Bundle.dual_dual] using g.dual a.dual

def run (g : Change) (a : Bundle A) (v : A → ℂ) : A → ℂ := g.apply (tab a v)

theorem run_eq (g : Change) (a : Bundle A) (v : A → ℂ) [f : Fintype A] :
    g.run a v = g.matrix a *ᵥ v := by
  cases Subsingleton.elim f (@Fintype.ofFinite _ a.finite)
  rfl

theorem scalar (g : Change) (v : Unit → ℂ) : g.run .empty v = v := by
  rw [run_eq,matrix,one_mulVec]

theorem scale (g : Change) (a : Bundle A) (v : A → ℂ) (z : ℂ) :
    g.run a (fun i => z * v i) = fun i => z * g.run a v i := by
  let := @Fintype.ofFinite A a.finite
  rw [run_eq,run_eq]
  exact Matrix.mulVec_smul (g.matrix a) z v

theorem perm_entry {e : A ≃ B} (p : a.Perm b e) (g : Change) (i j : A) :
    g.matrix b (e i) (e j) = g.matrix a i j := by
  induction p with
  | refl => rfl
  | comm => exact mul_comm _ _
  | assoc => exact (mul_assoc _ _ _).symm
  | unit => simp [matrix]
  | @symm _ _ _ _ e _ ih => simpa using (ih (e.symm i) (e.symm j)).symm
  | trans _ _ ih ig => exact (ig _ _).trans (ih _ _)
  | prod _ _ ih ig => exact congrArg₂ (· * ·) (ih _ _) (ig _ _)

theorem perm {e : A ≃ B} (g : Change) (p : a.Perm b e) (x : A → ℂ) :
    g.run b (fun j => x (e.symm j)) = fun j => g.run a x (e.symm j) := by
  let := @Fintype.ofFinite A a.finite
  let := @Fintype.ofFinite B b.finite
  rw [run_eq,run_eq]
  funext j
  exact Fintype.sum_equiv e.symm _ _ fun k => by simp [perm_entry p.symm]

theorem mat [Fintype A] [Fintype B] (g : Change) (a : Bundle A) (b : Bundle B)
    (X : Matrix A B ℂ) :
    g.run (a ⊙ₕ b) (fun z => X z.1 z.2) =
      fun z => (g.matrix a * X * (g.matrix b)ᵀ) z.1 z.2 := by
  rw [run_eq,matrix]
  change (g.matrix a ⊗ₖ g.matrix b) *ᵥ Xᵀ.vec =
    (g.matrix a * X * (g.matrix b)ᵀ)ᵀ.vec
  rw [kronecker_mulVec_vec,transpose_mul,transpose_mul,transpose_transpose,Matrix.mul_assoc]

theorem wire [Fintype A] [DecidableEq A] (g : Change) (a : Bundle A) :
    g.run (a ⊙ₕ a.dual) (fun z => (1 : Sq A) z.1 z.2) =
      fun z => (1 : Sq A) z.1 z.2 := by
  rw [g.mat,Matrix.mul_one,mul_eq_one_comm.mp (g.cancel a)]

theorem pair (g : Change) (a : Bundle A) (b : Bundle B) (x : A → ℂ) (y : B → ℂ) :
    g.run (a ⊙ₕ b) (fun z => x z.1 * y z.2) =
      fun z => g.run a x z.1 * g.run b y z.2 := by
  let := @Fintype.ofFinite A a.finite
  let := @Fintype.ofFinite B b.finite
  rw [run_eq,run_eq,run_eq,matrix]
  funext z
  simp only [mulVec,dotProduct,Fintype.sum_prod_type,kroneckerMap_apply,Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem join [Fintype I] (g : Change) (a : Bundle A) (b : Bundle B) (i : Bundle I)
    (x : A × I → ℂ) (y : I × B → ℂ) :
    g.run (a ⊙ₕ b) (fun z => ∑ j, x (z.1,j) * y (j,z.2)) =
      fun z => ∑ j, g.run (a ⊙ₕ i.dual) x (z.1,j) * g.run (i ⊙ₕ b) y (j,z.2) := by
  let := @Fintype.ofFinite A a.finite
  let := @Fintype.ofFinite B b.finite
  let X := Matrix.of fun r s => x (r,s)
  let Y := Matrix.of fun r s => y (r,s)
  change g.run (a ⊙ₕ b) (fun z => (X * Y) z.1 z.2) =
    fun z => ∑ j, g.run (a ⊙ₕ i.dual) (fun z => X z.1 z.2) (z.1,j) *
      g.run (i ⊙ₕ b) (fun z => Y z.1 z.2) (j,z.2)
  rw [g.mat,g.mat,g.mat]
  have he : (g.matrix a * X * (g.matrix i.dual)ᵀ) * (g.matrix i * Y * (g.matrix b)ᵀ) =
      g.matrix a * (X * Y) * (g.matrix b)ᵀ := by
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc (g.matrix i.dual)ᵀ,g.cancel,Matrix.one_mul]
  exact (congrArg (fun M : Matrix A B ℂ => fun z : A × B => M z.1 z.2) he).symm

theorem contract_vec [Fintype I] (X : Matrix A (I × I) ℂ) :
    X *ᵥ flat 1 = fun i => ∑ j, X i (j,j) := by
  funext i
  simp [mulVec,dotProduct,Fintype.sum_prod_type,flat,one_apply]

theorem trace [Fintype I] (g : Change) (a : Bundle A) (i : Bundle I)
    (x : A × I × I → ℂ) :
    g.run a (fun z => ∑ j, x (z,j,j)) =
      fun z => ∑ j, g.run (a ⊙ₕ i ⊙ₕ i.dual) x (z,j,j) := by
  let := @Fintype.ofFinite A a.finite
  let X := Matrix.of fun r s => x (r,s)
  have he : (g.matrix (i ⊙ₕ i.dual))ᵀ *ᵥ flat 1 = flat 1 := by
    rw [matrix,← kroneckerMap_transpose,← flat_act,act_kron,transpose_transpose,
      Matrix.mul_one,g.dual]
  change g.run a (fun z => ∑ j, X z (j,j)) =
    fun z => ∑ j, g.run (a ⊙ₕ i ⊙ₕ i.dual) (fun z => X z.1 z.2) (z,j,j)
  rw [g.mat,g.run_eq,← contract_vec,← contract_vec,← mulVec_mulVec,he,← mulVec_mulVec]

end Holant.Change
