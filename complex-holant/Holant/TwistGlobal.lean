import Holant.TwistWires

/-!
# Twisted conjugation on all measured slots and all copies

Each edge has its own sector. Shuffling the sheets of every edge
independently preserves the product commutator pairing.
-/

open Matrix
noncomputable section
namespace Holant.Measurement.Shift
open Classical Function Equiv Residual Residual.Scaling.Words RaySystem
variable {E K B : Type} [Fintype E] [DecidableEq E] [Fintype K] [DecidableEq K]
    {σ : Perm E} {s : Finset E} {b : E → B} (same : ∀ i, b (σ i) = b i)
    {G D : B → Type} [∀ i, CommGroup (G i)] [∀ i, Fintype (G i)]
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] (P : ∀ i, RaySystem (G i) (D i))

abbrev whole (b : E → B) (K : Type) [Fintype K] [DecidableEq K] :=
  assembled (fun _ : K => base P b)

def copies (K : Type) [Fintype K] [DecidableEq K] (D : B → Type)
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] :=
  productUnit (fun _ : K => permutation (pull same D))

theorem through (π : E → Perm K) (x : K → space G b) :
    (whole P b K).U (lifted same G π x) * copies same K D =
      copies same K D * (whole P b K).U (reorder (fun i => G (b i)) π x) := by
  apply Units.ext
  rw [Units.val_mul,Units.val_mul]
  simp only [whole,assembled,productUnit,copies,across_mul]
  apply congrArg across
  funext k
  exact congrArg Units.val (carry same P (reorder (fun i => G (b i)) π x k))

variable [∀ i, Nonempty (D i)]

theorem shuffled (π : E → Perm K) (x y : K → space G b) :
    (whole P b K).omega (reorder (fun i => G (b i)) π x)
      (reorder (fun i => G (b i)) π y) = (whole P b K).omega x y := by
  rw [whole,assembled_omega,assembled_omega]
  simp only [base,assembled_omega]
  rw [Finset.prod_comm,Finset.prod_comm (s := Finset.univ) (t := Finset.univ (α := E))]
  exact Finset.prod_congr rfl fun i _ =>
    Equiv.prod_comp (π i) (fun k => (P (b i)).omega (x k i) (y k i))

theorem lifted_omega (π : E → Perm K) (x y : K → space G b) :
    (whole P b K).omega (lifted same G π x) (lifted same G π y) =
      (whole P b K).omega x y :=
  ((whole P b K).omega_transport (copies same K D) _ _ (through same P π) x y).trans
    (shuffled P π x y)

end Holant.Measurement.Shift
