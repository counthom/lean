import Holant.ResidualPositions

/-!
# The product formula for one word in prescribed slot frames

An arbitrary nonzero entry supplies a simultaneous normalization for
all the pairs. The resulting matrices are nonsingular and intertwine
the exact physical transfer relation, which determines each ray.
-/

namespace Holant.Residual
open Matrix Measurement Classical
noncomputable section

variable {A B E F : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

def pairMoves (L : TraceEmbedding E A) (R : TraceEmbedding F B) (H : Sq (A × B))
    (X : Sq E) (Y : Sq F) : Prop := jointMove H (L.repr X) (R.repr Y)

theorem NonsingularPair.ne_zero [Nonempty E] {M : Matrix E F ℂ} (h : NonsingularPair M) :
    M ≠ 0 := by
  obtain ⟨R, hr, _⟩ := h
  rintro rfl
  rw [Matrix.zero_mul] at hr
  exact zero_ne_one hr

theorem same_pair_ray [Nonempty E] {L : TraceEmbedding E A} {R : TraceEmbedding F B}
    {H K : Sq (A × B)} {M N : Matrix E F ℂ} {c : ℂ}
    (h : BothWays (pairMoves L R H)) (hc : K = c • H)
    (hm : NonsingularPair M) (hn : NonsingularPair N)
    (ht : Intertwines (pairMoves L R H) M) (hs : Intertwines (pairMoves L R K) N) :
    ∃ z : ℂ, z ≠ 0 ∧ N = z • M := by
  obtain ⟨z, hz⟩ := h.proportional ht
    (N := N) (fun X Y he => hs X Y (jointMove_of_scalar hc he)) hm.ne_zero
  exact ⟨z, fun he => hn.ne_zero (by rw [hz, he, zero_smul]), hz⟩

variable {I : Type} {V : I → Type} {D : ∀ i, Neighbour i → Type}
  [Fintype I] [DecidableEq I] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  [∀ i j, Fintype (D i j)] [∀ i j, DecidableEq (D i j)]
  {T : ∀ i j, TraceEmbedding (D i j) (V i)}

/-- The matrices are given for both orientations. The displayed product
uses only one orientation of each pair. -/
structure PairedWord (U : ∀ i, TensorFrame (T i)) (v : (∀ i, V i) → ℂ) where
  scale : ℂ
  pair : ∀ p : End I, Matrix (AtEnd D p) (AtEnd D (other p)) ℂ
  nonzero : scale ≠ 0
  nonsingular : ∀ p, NonsingularPair (pair p)
  both : ∀ p, BothWays (physicalMoves T v p)
  transport : ∀ p, Intertwines (physicalMoves T v p) (pair p)
  entry : ∀ y, entries U v y = scale * ∏ p ∈ oriented I, pair p (y p) (y (other p))

theorem pair_formula (U : ∀ i, TensorFrame (T i)) {v : (∀ i, V i) → ℂ}
    (hv : v ≠ 0) (hr : ∀ i j, Realizes (T i j) (ToSlot (rowAt v i) j)) :
    Nonempty (PairedWord U v) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp (entries_ne U hv)
  change entries U v x ≠ 0 at hx
  exact ⟨{ scale := entries U v x
           pair := fun p => pairAt (entries U v) x p (other p)
           nonzero := hx
           nonsingular := fun p => pairAt_nonsingular (other_ne p) hx (entries_both hr U p)
           both := physical_both hr
           transport := fun p => pairAt_moves U p x
           entry := fun y => end_matching.tensor_product y hx (fun p _ => entries_both hr U p) }⟩

end
end Holant.Residual
