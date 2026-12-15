import Holant.TwistInsert

/-! # The common symmetry of the equal-copy projectors -/

open Matrix
noncomputable section
namespace Holant.Measurement.Shift
open Classical Function Equiv Residual Residual.Scaling.Words RaySystem
variable {E K B : Type} [Fintype E] [DecidableEq E] [Fintype K] [DecidableEq K]
    {σ : Perm E} {s : Finset E} {b : E → B} (same : ∀ i, b (σ i) = b i)
    {G D : B → Type} [∀ i, CommGroup (G i)] [∀ i, Fintype (G i)]
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] (P : ∀ i, RaySystem (G i) (D i))
open Closing

abbrev bundle (D : B → Type) (b : E → B) (K : Type) := byCopy (fun i => D (b i)) K

def together (L : ∀ i, Sq (K → D (b i))) : Sq (K → space D b) :=
  (across L).submatrix (bundle D b K).symm (bundle D b K).symm

theorem diagonal_letters (g : space G b) :
    ((whole P b K).U (fun _ => g)).val =
      together (b := b) (D := D) (fun i => tensor fun _ : K => ((P (b i)).U (g i)).val) := by
  ext x y
  change (∏ j, ∏ i, ((P (b i)).U (g i)).val (x j i) (y j i)) =
    ∏ i, ∏ j, ((P (b i)).U (g i)).val (x j i) (y j i)
  rw [Finset.prod_comm]

variable (L : ∀ i, Sq (K → D (b i)))
  (central : ∀ i g, Commute (L i) (tensor (fun _ : K => ((P (b i)).U g).val)))

include central in
theorem commutes (g : space G b) :
    Commute ((whole P b K).U (fun _ => g)).val (together (b := b) (D := D) L) := by
  rw [diagonal_letters]
  unfold together Commute SemiconjBy
  rw [submatrix_mul_equiv,submatrix_mul_equiv,across_mul,across_mul]
  simp only [(central _ _).eq]

variable [∀ i, Nonempty (D i)] [Nonempty K]

include central in
theorem scalar_expansion (d : Starts σ s) :
    ∃ c : (K → space G b) → ℂ, ∀ T : K → Sq (space D b),
      (tensor T * together (b := b) (D := D) L).trace =
        ∑ x, c x * ∏ j, (T j * bridge same P (x j) (reorderAt (byEdge K s) x j)).trace := by
  obtain ⟨c,e⟩ := insert same P d (together (b := b) (D := D) L) (commutes P L central)
  refine ⟨c,fun T => ?_⟩
  rw [← e,Matrix.mul_sum,trace_sum]
  exact Finset.sum_congr rfl fun x _ => by
    rw [Matrix.mul_smul,trace_smul,smul_eq_mul,tensor_mul,tensor_trace]

end Holant.Measurement.Shift
