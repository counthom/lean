import Holant.TwistDummies

/-! # The expansion holds for different open tensors on every sheet -/

open Matrix
noncomputable section
namespace Holant.Measurement.Shift
open Classical Function Equiv Residual Residual.Scaling.Words RaySystem
variable {E K B : Type} [Fintype E] [DecidableEq E] [Fintype K] [DecidableEq K]
    {σ : Perm E} {s : Finset E} {b : E → B} (same : ∀ i, b (σ i) = b i)
    {G D : B → Type} [∀ i, CommGroup (G i)] [∀ i, Fintype (G i)]
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] (P : ∀ i, RaySystem (G i) (D i))
open Closing

def equal (T : K → Sq (space D b)) (L : ∀ i, Sq (K → D (b i))) :=
  close ((tensor T).submatrix (bundle D b K) (bundle D b K)) L

omit [∀ i, DecidableEq (D i)] in
theorem equal_eq (T : K → Sq (space D b)) (L : ∀ i, Sq (K → D (b i))) :
    equal (b := b) (D := D) T L = (tensor T * together (b := b) (D := D) L).trace := by
  let e := bundle D b K
  have g : ((tensor T).submatrix e e).submatrix e.symm e.symm = tensor T := by
    ext x y
    simp only [submatrix_apply,Equiv.apply_symm_apply]
  unfold equal close together
  rw [← reindexed_trace e.symm,← submatrix_mul_equiv _ _ e.symm e.symm e.symm,g]

variable [∀ i, Nonempty (D i)] [Nonempty K]

theorem formula (d : Starts σ s) (L : ∀ i, Sq (K → D (b i)))
    (central : ∀ i g, Commute (L i) (tensor (fun _ : K => ((P (b i)).U g).val))) :
    ∃ c : (K → space G b) → ℂ, ∀ T : K → Sq (space D b),
      equal (b := b) (D := D) T L =
        ∑ x, c x * ∏ j, opposite same P (T j) (x j) (reorderAt (byEdge K s) x j) := by
  obtain ⟨c,e⟩ := scalar_expansion same P L central d
  let n := ∏ _ : K, normal D b
  have nz : n ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => normal_ne
  refine ⟨fun x => c x / n,fun T => ?_⟩
  rw [equal_eq,e T]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [opposite_eq,Finset.prod_mul_distrib]
  rw [← mul_assoc,div_mul_cancel₀ _ nz]

end Holant.Measurement.Shift
