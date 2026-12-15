import Holant.TwistPairing
import Holant.TwistShuffle

/-! # The operator for continuing a dummy wire through a batch -/

open Matrix
noncomputable section
namespace Holant.Measurement.Shift
open Classical Function Equiv Residual Residual.Scaling.Words RaySystem
variable {E K B : Type} [Fintype E] [DecidableEq E] [Fintype K] [DecidableEq K]
    {σ : Perm E} {s : Finset E} {b : E → B} (same : ∀ i, b (σ i) = b i)
    {G D : B → Type} [∀ i, CommGroup (G i)] [∀ i, Fintype (G i)]
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] (P : ∀ i, RaySystem (G i) (D i))

def permutation {A : Type} [Fintype A] [DecidableEq A] (e : Perm A) : RayMatrix A where
  val := (1 : Sq A).submatrix id e
  inv := (1 : Sq A).submatrix e id
  val_inv := (submatrix_mul_equiv 1 1 id e id).trans (by rw [Matrix.one_mul]; rfl)
  inv_val := (submatrix_mul_equiv 1 1 e (Equiv.refl _) e).trans
    (by rw [Matrix.one_mul,submatrix_one_equiv])

theorem interlace {A : Type} [Fintype A] [DecidableEq A] (e : Perm A) (M N : RayMatrix A)
    (h : M.val.submatrix e e = N.val) : M * permutation e = permutation e * N := by
  apply Units.ext
  rw [Units.val_mul,Units.val_mul,← h]
  refine (submatrix_mul_equiv M.val 1 id (Equiv.refl _) e).trans ?_
  exact Eq.trans (by rw [Matrix.mul_one,Matrix.one_mul] : _ =
    ((1 : Sq A) * M.val).submatrix id e) (submatrix_mul_equiv 1 M.val id e e).symm

abbrev space (V : B → Type) (b : E → B) := ∀ i, V (b i)
abbrev base (b : E → B) := assembled (fun i => P (b i))

theorem carry (g : space G b) :
    (base P b).U (pull same G g) * permutation (pull same D) =
      permutation (pull same D) * (base P b).U g := by
  apply interlace
  ext x y
  change (∏ i, ((P (b i)).U (pull same G g i)).val (pull same D x i) (pull same D y i)) =
    ∏ i, ((P (b i)).U (g i)).val (x i) (y i)
  have e {a c : B} (h : a = c) (u : G a) (v w : D a) :
      ((P c).U (castBack G h u)).val (castBack D h v) (castBack D h w) =
        ((P a).U u).val v w := by subst c; rfl
  exact Fintype.prod_equiv σ _ _ fun i => e (same i) _ _ _

end Holant.Measurement.Shift
