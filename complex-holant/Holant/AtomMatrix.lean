import Holant.AtomCircuits
import Holant.PairCircuit

/-! # The finite-dimensional matrices read along each projected circuit -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Analysis
open Classical Replica Residual Measurement Holant.Layout.Path

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k : Subfield ℂ} {y : Data R N} {a : Analysis k R N y} {n : ℕ}
open Equiv Function Residual.Scaling.Words

variable {h : a.Stable n} {t : Valid a.closed y}

abbrev size (p : Spots h t) := Fintype.card (a.SpaceAt t (inbound p))

theorem nontrivial (p : Spots h t) : 2 ≤ size p :=
  (inbound p).val.2.property.trans_eq (degree_eq ((a.chart n (inbound p).val.1).represents _))

theorem step_pair (p : Spots h t) :
    NonsingularPair (A := a.SpaceAt t (inbound p)) (B := a.SpaceAt t (outbound p))
      (matrixAt h p.2.val) := (table_spec h p.2.val).1

theorem same_size (p : Spots h t) : size (circuit h t p) = size p := by
  unfold size
  rw [connection]
  exact (step_pair p).card.symm

def stepMatrix (p : Spots h t) : Cover.GL ℂ (size p) := (step_pair p).square

def readAt (p q : Spots h t) : Cover.GL ℂ (size p) := resizeGL (stepMatrix q) (size p)

def number (h : a.Stable n) (t : Valid a.closed y) :
    (∀ w : a.Wire t n, a.SpaceAt t w) ≃ (∀ p : Spots h t, Fin (size p)) :=
  ((Equiv.piCongrLeft (a.SpaceAt t) (positions h t)).symm).trans
    (Equiv.piCongrRight (fun _ => Fintype.equivFin _))

theorem numbered (x : ∀ w : a.Wire t n, a.SpaceAt t w) (p : Spots h t) :
    number h t x p = Fintype.equivFin _ (x (inbound p)) := rfl

theorem next_number (x : ∀ w : a.Wire t n, a.SpaceAt t w) (p : Spots h t) :
    Fin.cast (same_size p) (number h t x (circuit h t p)) =
      (step_pair p).label (x (outbound p)) := by
  apply Fin.ext
  change (Fintype.equivFin (a.SpaceAt t (inbound (circuit h t p)))
    (x (inbound (circuit h t p)))).val =
    (Fintype.equivFin (a.SpaceAt t (outbound p)) (x (outbound p))).val
  exact congrArg (fun w : a.Wire t n => (Fintype.equivFin _ (x w)).val) (connection p)

theorem read_entry (x : ∀ w : a.Wire t n, a.SpaceAt t w) (p : Spots h t) :
    Starts.entry size (σ := circuit h t) same_size readAt (number h t x) p =
      matrixAt h p.2.val (x (inbound p)) (x (outbound p)) := by
  rw [Starts.entry,readAt,resizeGL,dite_eq_left rfl,next_number,numbered]
  exact (step_pair p).entry _ _

end Holant.Layout.Network.Analysis
