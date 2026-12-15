import Holant.ResidualCircuitNetwork
import Holant.ResidualIntertwiners

/-!
# From rectangular nonsingular pairs to square matrices

The incoming factor is the column index. A choice of basis labels on
each wire is used identically at the two ends of the wire.
-/

open Matrix
noncomputable section
namespace Holant.Residual
open Classical Equiv Scaling.Words

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {M : Matrix A B ℂ} (h : NonsingularPair M)

def NonsingularPair.label : B ≃ Fin (Fintype.card A) :=
  (Fintype.equivFin B).trans (finCongr h.card.symm)

def NonsingularPair.square : Cover.GL ℂ (Fintype.card A) where
  val := Mᵀ.submatrix h.label.symm (Fintype.equivFin A).symm
  inv := h.chooseᵀ.submatrix (Fintype.equivFin A).symm h.label.symm
  val_inv := by
    rw [submatrix_mul_equiv,← transpose_mul,h.choose_spec.2,transpose_one,submatrix_one_equiv]
  inv_val := by
    rw [submatrix_mul_equiv,← transpose_mul,h.choose_spec.1,transpose_one,submatrix_one_equiv]

theorem NonsingularPair.entry (x : A) (y : B) :
    h.square.val (h.label y) (Fintype.equivFin A x) = M x y := by
  change M ((Fintype.equivFin A).symm (Fintype.equivFin A x)) (h.label.symm (h.label y)) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

def resizeGL {m : ℕ} (M : Cover.GL ℂ m) (k : ℕ) : Cover.GL ℂ k :=
  if e : m = k then e ▸ M else 1

theorem resizeGL_apply {m k : ℕ} (M : Cover.GL ℂ m) (e : m = k) (i j : Fin m) :
    (resizeGL M k).val (Fin.cast e i) (Fin.cast e j) = M.val i j := by
  subst k
  simp [resizeGL]

variable {D : Type} {σ : Perm D} (r : D → ℕ)
    (stable : ∀ u, r (σ u) = r u) (L : ∀ u, Cover.GL ℂ (r u))

theorem aligned_square :
    Starts.Aligned r stable (fun u v => resizeGL (L v) (r u)) := by
  intro u k i j
  rw [resizeGL_apply]
  simp [resizeGL]

end Holant.Residual
