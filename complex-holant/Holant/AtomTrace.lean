import Holant.AtomMatrix

/-!
# Exact circuit evaluation on the actual graph

All matrices refer to the common table for the indicated endpoint
sectors. Only the vertex scalars use complete words.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Analysis
open Classical Replica Residual Measurement Holant.Layout.Path

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k : Subfield ℂ} {y : Data R N} {a : Analysis k R N y} {n : ℕ}
open Equiv Function Residual.Scaling.Words

variable (h : a.Stable n) (t : Valid a.closed y)

def wordWeight := ∏ i, scalar h (t.val i)

theorem weight_ne : wordWeight h t ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ => scalar_ne h (t.val i))

theorem factor_all (x : ∀ w : a.Wire t n, a.SpaceAt t w) :
    (∏ i, a.components n (t.val i) (fun p => x (a.wire t p))) =
      wordWeight h t * ∏ p : Spots h t,
        Starts.entry size (σ := circuit h t) same_size readAt (number h t x) p := by
  have hw (i) := word_formula h (t.val i) (fun p => x (a.wire t p))
  refine (Finset.prod_congr rfl fun i _ => hw i).trans ?_
  rw [Finset.prod_mul_distrib]
  apply congrArg (wordWeight h t * ·)
  symm
  refine (Finset.prod_congr rfl fun p _ => read_entry x p).trans ?_
  exact Fintype.prod_sigma _

theorem circuit_sum : numerical y (selected t.val) =
    wordWeight h t * Starts.contraction size (σ := circuit h t) same_size readAt := by
  rw [a.wire_sum t n,Starts.contraction,Finset.mul_sum]
  let : DecidableEq (Spots h t) := fun x y => Classical.propDecidable (x = y)
  apply Fintype.sum_equiv (number h t)
  exact factor_all h t

def loopTrace {h : a.Stable n} {t : Valid a.closed y} (p : Spots h t) : ℂ :=
  (Cover.read (readAt p) (Cover.segment (fun j => (circuit h t ^ j) p)
    (minimalPeriod (routes h).perm (project p)))).val.trace

def traces := ∏ p : firstSpots h t, loopTrace p.val

theorem trace_formula : numerical y (selected t.val) = wordWeight h t * traces h t := by
  rw [circuit_sum h t]
  apply congrArg (wordWeight h t * ·)
  refine (Starts.factor size same_size readAt (start_once h t) (aligned_square _ _ stepMatrix)).trans ?_
  exact Finset.prod_congr rfl fun p _ => by rw [circuit_period]; rfl

theorem physical_trace : Network.value a.x (selected t.val) = wordWeight h t * traces h t :=
  (a.minimum.value a.closed _).symm.trans (trace_formula h t)

theorem weighted_trace (w : Choice N → ℂ) :
    ∑ u, w u * Network.value a.x u =
      ∑ u : Valid a.closed y, w (selected u.val) * (wordWeight h u * traces h u) := by
  rw [a.minimum.sum a.closed w]
  exact Finset.sum_congr rfl fun u _ => congrArg (_ * ·) (trace_formula h u)

end Holant.Layout.Network.Analysis
