import Holant.TwistOpposite
import Holant.PhaseTyped

/-! # The twisted operator is precisely the opposite dummy contraction -/

open Matrix
noncomputable section
namespace Holant.Measurement.Shift
open Classical Function Equiv Residual Residual.Scaling.Words RaySystem
variable {E K B : Type} [Fintype E] [DecidableEq E] [Fintype K] [DecidableEq K]
    {σ : Perm E} {s : Finset E} {b : E → B} (same : ∀ i, b (σ i) = b i)
    {G D : B → Type} [∀ i, CommGroup (G i)] [∀ i, Fintype (G i)]
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] (P : ∀ i, RaySystem (G i) (D i))
open Closing

theorem dummy_matrix (D : B → Type) [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] :
    (dummy (fun i => D (b i)) σ (sizes σ D b same))ᵀ = (permutation (pull same D)).val := by
  have e (x : space D b) : shift _ σ (sizes σ D b same) x = pull same D x := by
    have r {a c : B} (h : a = c) (u : D a) :
        (Fintype.equivFin (D c)).symm (Fin.cast (congrArg (count D) h) (Fintype.equivFin _ u)) =
          castBack D h u := by
      subst c
      exact Equiv.symm_apply_apply _ _
    funext i
    exact r (same i) _
  ext x y
  rw [transpose_apply,dummy_entry,e,delta]
  change _ = (1 : Sq (space D b)) x (pull same D y)
  rw [one_apply,propext (show pull same D y = x ↔ x = pull same D y from eq_comm)]
  split_ifs <;> rfl

def endsGate {A H : Type} [Fintype A] [DecidableEq A] [Fintype H] [CommGroup H]
    (Q : RaySystem H A) (x y : H) :=
  (Fintype.card A : ℂ)⁻¹ • cross (Q.U x).val ((Q.U y)⁻¹).val

theorem endsGate_same {A H : Type} [Fintype A] [DecidableEq A] [Fintype H] [CommGroup H]
    (Q : RaySystem H A) (x : H) : endsGate Q x x = Q.mixedGate x := rfl

def opposite (T : Sq (space D b)) (x y : space G b) :=
  close (auxiliary T (dummy (fun i => D (b i)) σ (sizes σ D b same)))
    (fun i => endsGate (P (b i)) (x i) (y i))

def normal (D : B → Type) [∀ i, Fintype (D i)] (b : E → B) : ℂ :=
  ∏ i, (Fintype.card (D (b i)) : ℂ)⁻¹

omit [DecidableEq E] [∀ i, DecidableEq (D i)] in
theorem normal_ne [∀ i, Nonempty (D i)] : normal D b ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

theorem opposite_eq (T : Sq (space D b)) (x y : space G b) :
    opposite same P T x y = normal D b * (T * bridge same P x y).trace := by
  unfold opposite endsGate
  rw [scaled_cross,dummy_matrix]
  rfl

end Holant.Measurement.Shift
