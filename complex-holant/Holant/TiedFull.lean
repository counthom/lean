import Holant.TiedNetwork

/-!
# Tying labels preserves every full cut

This is the complex analogue of the tying lemma. Old returns with zero
trace can disappear. Closure under splicing of the new returns and the
nonzero-trace theorem suffice to recover identity on each individual copy.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Tied
open Classical Replica Residual Network
variable {E X K : Type} [Fintype K] [DecidableEq K] [Fintype E] [Fintype X]
    {R : E → Edge} {N : X → Node R} {x : Data R N}
    {i : X} {j : (N i).I} {s : (edgeAt N i j).I} {M : Sq ((edgeAt N i j).V s)}

theorem cut (k : K) (m : ReturnAt x i j s M) :
    ReturnAt (copies K x) i (k,j) s (M.trace ^ Fintype.card (Neighbour k) • M) := by
  obtain ⟨r,h⟩ := tags K R
  cases m with
  | cut t P p =>
    obtain ⟨Q,q,e⟩ := replicate_cut (piece R N i t) (piece (edges K R) (nodes K N) i t)
      (separateShape h i t) (x ⟨i,t⟩) (z := copies K x ⟨i,t⟩) (k := k) (i := j) (j := (k,j))
      (e := Equiv.refl _) (fun _ => ⟨rfl,fun _ => rfl⟩) (rows K x i t) (names h x) p
    change _ = (((piece R N i t).row j (x ⟨i,t⟩) * P).trace ^ Fintype.card (Neighbour k)) •
      ((piece R N i t).row j (x ⟨i,t⟩) * P) at e
    rw [← e]
    exact ReturnAt.cut (x := copies K x) (i := i) (j := (k,j)) t Q q

theorem returns (k : K) (h : Returns x i j s) : Returns (copies K x) i (k,j) s := by
  apply Visibility.tied (S := {M | ReturnAt x i j s M})
    (B := returnSpan (copies K x) i (k,j) s) (Fintype.card (Neighbour k))
    (fun _ a _ b => ReturnAt.mul a b) h (fun _ a _ b => return_mul a b)
  exact fun _ a => Submodule.subset_span (cut k a)

theorem full (K : Type) [Fintype K] [DecidableEq K] (h : FullCuts x) :
    FullCuts (copies K x) :=
  fun i j s => returns j.1 (h i j.2 s)

end Holant.Layout.Tied
