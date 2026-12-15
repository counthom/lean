import Holant.PhaseIdentities
import Holant.ResidualCircuitNetwork

/-!
# Opposite auxiliary wires contribute a product of dimensions

The permutation records the pairing of free auxiliary ends inside
vertex batches. Each orbit leaves exactly one free sector coordinate.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Measurement.Closing
open Classical Residual

variable {E M : Type} [Fintype E] [DecidableEq E] {V L : E → Type}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Fintype (L i)]

open Equiv Residual.Scaling.Words

abbrev count (V : E → Type) [∀ i, Fintype (V i)] (i : E) := Fintype.card (V i)

variable (V) (σ : Perm E) (same : ∀ i, count V (σ i) = count V i)

def straight (i : E) : V (σ i) ≃ V i :=
  ((Fintype.equivFin _).trans (finCongr (same i))).trans (Fintype.equivFin _).symm

def dummy : Open V := of fun x y => ∏ i, delta (straight V σ same i (x (σ i))) (y i)

def dimensions (s : Finset E) : ℂ := ∏ i : s, (count V i : ℂ)

omit [Fintype E] [DecidableEq E] [∀ i, DecidableEq (V i)] in
theorem identity_aligned : Starts.Aligned (count V) same
    (fun i _ => (1 : Cover.GL ℂ (count V i))) := by
  intro i m x y
  simp [one_apply,Fin.cast_inj]

omit [Fintype E] [DecidableEq E] in
theorem identity_read {r : ℕ} (u : List E) :
    Cover.read (fun _ => (1 : Cover.GL ℂ r)) u = 1 := by
  induction u with
  | nil => rfl
  | cons i u ih => rw [Cover.read,ih,mul_one]

omit [Fintype E] [DecidableEq E] [∀ i, DecidableEq (V i)] in
theorem straight_entry (x : Boundary V) (i : E) :
    delta (straight V σ same i (x (σ i))) (x i) =
      Starts.entry (count V) same (fun i _ => (1 : Cover.GL ℂ (count V i)))
        (fun j => Fintype.equivFin _ (x j)) i := by
  rw [Starts.entry,Units.val_one,one_apply,delta]
  simp only [straight,Equiv.trans_apply,Equiv.symm_apply_eq,finCongr_apply]

omit [∀ i, DecidableEq (V i)] in
theorem dummy_trace {s : Finset E} (hs : Starts σ s) :
    (dummy V σ same).trace = dimensions V s := by
  let L : ∀ i, E → Cover.GL ℂ (count V i) := fun _ _ => 1
  have he : (dummy V σ same).trace = Starts.contraction (count V) same L := by
    unfold Matrix.trace Starts.contraction
    let : Fintype (Boundary V) := inferInstance
    let : DecidableEq E := fun x y => Classical.propDecidable (x = y)
    apply Fintype.sum_equiv (Equiv.piCongrRight fun i => Fintype.equivFin (V i))
    intro x
    exact Finset.prod_congr rfl fun i _ => straight_entry V σ same x i
  rw [he,Starts.factor _ _ L hs (identity_aligned V σ same)]
  simp only [L,identity_read,Units.val_one,trace_one,Fintype.card_fin,dimensions]

omit [Fintype E] [DecidableEq E] [∀ i, DecidableEq (V i)] in
theorem dimensions_ne [∀ i, Nonempty (V i)] (s : Finset E) : dimensions V s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.cast_ne_zero.mpr Fintype.card_ne_zero

end Holant.Measurement.Closing
