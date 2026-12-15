import Holant.TwistGlobal
import Holant.PhaseIdentities

/-!
# An equal-copy insertion as a sum over opposite line labels

The coefficient family is chosen before the open tensors. On each
measured edge the list of labels on one side is a permutation of the
list on the other side.
-/

open Matrix
noncomputable section
namespace Holant.Measurement.Shift
open Classical Function Equiv Residual Residual.Scaling.Words RaySystem
variable {E K B : Type} [Fintype E] [DecidableEq E] [Fintype K] [DecidableEq K]
    {σ : Perm E} {s : Finset E} {b : E → B} (same : ∀ i, b (σ i) = b i)
    {G D : B → Type} [∀ i, CommGroup (G i)] [∀ i, Fintype (G i)]
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] (P : ∀ i, RaySystem (G i) (D i))

open Closing

def bridge (x y : space G b) : Sq (space D b) :=
  ((base P b).U x).val * (permutation (pull same D)).val * (((base P b).U y)⁻¹).val

abbrev reorderAt (π : E → Perm K) (x : K → space G b) (j : K) : space G b :=
  fun i => x (π i j) i

variable [∀ i, Nonempty (D i)] [Nonempty K]

theorem insert (d : Starts σ s) (A : Sq (K → space D b))
    (h : ∀ g : space G b, Commute ((whole P b K).U (fun _ => g)).val A) :
    ∃ c : (K → space G b) → ℂ, ∑ x, c x •
      tensor (fun j => bridge same P (x j) (reorderAt (byEdge K s) x j)) = A := by
  let π := byEdge K s
  let f := lifted same G π
  let r := reorder (fun i => G (b i)) π
  have g (x) (l : f x = x) : r x = x ∧ Commute ((whole P b K).U x).val A := by
    have e := diagonal same G d l
    constructor
    · exact funext fun j => funext fun i => congrFun (e (π i j) j) i
    let j := Classical.arbitrary K
    have w : x = fun _ => x j := funext fun k => e k j
    rw [w]
    exact h _
  obtain ⟨c,e⟩ := (whole P b K).inserted_expansion f r (lifted_omega same P π)
    (Shift.copies same K D) (through same P π) A g
  refine ⟨c,Eq.trans (Finset.sum_congr rfl fun x _ => ?_) e⟩
  apply congrArg (c x • ·)
  change _ = across (fun j => ((base P b).U (x j)).val) *
    across (fun _ : K => (permutation (pull same D)).val) *
    across (fun j => (((base P b).U (r x j))⁻¹).val)
  rw [across_mul,across_mul]
  rfl

end Holant.Measurement.Shift
