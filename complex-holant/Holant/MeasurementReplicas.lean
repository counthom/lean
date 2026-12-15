import Holant.MeasurementSectorMixed
import Holant.MeasurementAxes

/-!
# Matched tensor powers of sector coordinates

Replicating the embedding and the retraction gives a decomposition of the
matched space. The full ambient tensor product is kept throughout. The
positive number of slots ensures that distinct sector images are disjoint.
-/

namespace Holant.Measurement
open Matrix
noncomputable section

variable {J U V W A : Type} [Fintype J]

def rectangle (M : J → Matrix U V ℂ) : Matrix (J → U) (J → V) ℂ :=
  of fun x y => ∏ i, M i (x i) (y i)

theorem rectangle_sq (M : J → Sq U) : rectangle M = tensor M := rfl

variable [DecidableEq J]

theorem rectangle_mul [Fintype V] (M : J → Matrix U V ℂ) (N : J → Matrix V W ℂ) :
    rectangle M * rectangle N = rectangle (fun i => M i * N i) := by
  ext x y
  simp only [Matrix.mul_apply, rectangle, of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i z => M i (x i) z * N i z (y i))).symm

variable [Nonempty J]

omit [DecidableEq J] in
theorem rectangle_zero : rectangle (fun _ : J => (0 : Matrix U V ℂ)) = 0 := by
  ext x y
  simp [rectangle]

namespace Corners
variable {B : Type} {D : B → Type} [Fintype W] [Fintype A]
  [∀ b, Fintype (D b)] [∀ b, DecidableEq (D b)] (S : Corners W D)

def replicas (e : A ≃ (J → W)) : Corners A (fun b => J → D b) where
  put b := (rectangle (fun _ : J => S.put b)).submatrix e id
  read b := (rectangle (fun _ : J => S.read b)).submatrix id e
  same b := by
    rw [submatrix_mul_equiv, rectangle_mul, submatrix_id_id]
    simp only [S.same, rectangle_sq, tensor_one]
  other b c h := by
    rw [submatrix_mul_equiv, rectangle_mul, submatrix_id_id]
    simp only [S.other _ _ h, rectangle_zero]

theorem replicas_into (e : A ≃ (J → W)) (b : B) (X : J → Sq (D b)) :
    (S.replicas e).into b (tensor X) =
      (tensor fun i => S.into b (X i)).submatrix e e := by
  let L := rectangle (fun _ : J => S.put b)
  let R := rectangle (fun _ : J => S.read b)
  have he : L * tensor X * R = tensor (fun i => S.into b (X i)) := by
    unfold L R
    rw [← rectangle_sq, rectangle_mul, rectangle_mul]
    rfl
  rw [← he, submatrix_mul _ _ e id e Function.bijective_id,
    submatrix_mul _ _ e id id Function.bijective_id, submatrix_id_id]
  rfl

theorem replicas_one (e : A ≃ (J → W)) (b : B) :
    (S.replicas e).into b 1 = (tensor fun _ => S.into b 1).submatrix e e := by
  rw [← S.replicas_into e b (fun _ => 1), tensor_one]

end Corners
end
end Holant.Measurement
