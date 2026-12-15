import Holant.PhaseAmbient

/-!
# Copying the open tensor commutes with the sector maps

Group all copies on the same edge together, using the very
equivalences in the legal presentations of the measured types.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Measurement.Closing
open Classical Residual

variable {E M : Type} [Fintype E] [DecidableEq E] {V L : E → Type}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Fintype (L i)]
variable {B : E → Type}
    {D : ∀ i, B i → Type} [∀ i b, Fintype (D i b)] [∀ i b, DecidableEq (D i b)]
    (S : ∀ i, Corners (V i) (D i)) (b : ∀ i, B i)

variable {A : E → Type} (e : ∀ i, A i ≃ (M → V i)) [Fintype M] [DecidableEq M] [Nonempty M]

def bySheet : Boundary A ≃ (M → Boundary V) :=
  (Equiv.piCongrRight e).trans (byCopy V M)

def sheets (T : Open V) : Open A :=
  (tensor (fun _ : M => T)).submatrix (bySheet e) (bySheet e)

variable [∀ i, Fintype (A i)]

omit [DecidableEq E] [∀ i b, Fintype (D i b)] [∀ i, DecidableEq (V i)] in
theorem sheet_put : place (fun i => (S i).replicas (e i)) b =
    (rectangle (fun _ : M => place S b)).submatrix (bySheet e) (byCopy (subspace D b) M) := by
  ext x y
  change (∏ i, ∏ j, (S i).put (b i) (e i (x i) j) (y i j)) =
    ∏ j, ∏ i, (S i).put (b i) (e i (x i) j) (y i j)
  exact Finset.prod_comm

omit [DecidableEq E] [∀ i b, Fintype (D i b)] [∀ i, DecidableEq (V i)] in
theorem sheet_read : takeOut (fun i => (S i).replicas (e i)) b =
    (rectangle (fun _ : M => takeOut S b)).submatrix (byCopy (subspace D b) M) (bySheet e) := by
  ext x y
  change (∏ i, ∏ j, (S i).read (b i) (x i j) (e i (y i) j)) =
    ∏ j, ∏ i, (S i).read (b i) (x i j) (e i (y i) j)
  exact Finset.prod_comm

omit [∀ i, DecidableEq (V i)] [∀ i b, Fintype (D i b)] in
theorem restrict_copies (T : Open V) :
    restrict (fun i => (S i).replicas (e i)) b (sheets e T) = copies (restrict S b T) M := by
  rw [restrict,sheet_read,sheet_put,sheets,submatrix_mul_equiv,submatrix_mul_equiv,
    ← rectangle_sq,rectangle_mul,rectangle_mul]
  rfl

end Holant.Measurement.Closing
