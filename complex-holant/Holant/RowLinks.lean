import Holant.RowGram
import Holant.TargetCross

/-!
# Reading a two-slot marginal at its actual endpoints
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Layout
open Classical Replica Residual

variable {I A B Z S : Type} [Fintype I] [DecidableEq I] {U W : I → Type}
  {w : ∀ i, Bundle (W i)} {a : Bundle A} {z : Bundle Z} {k : Subfield ℂ} {Γ : Menu}
  [Fintype A] [DecidableEq A] [Fintype Z] [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
  {V : S → Type} [∀ r, Fintype (V r)] [∀ r, DecidableEq (V r)]
  {E : ∀ r, Matrix A (V r) ℂ} {f : Z → Matrix A (∀ i, W i) ℂ}

theorem right_empty (i : I) (p : Packing (fun j : (∅ : Finset I) => w j.val))
    (q : Packing (fun j : {m // m ∉ insert i (∅ : Finset I)} => w j.val))
    (v : Matrix A (∀ i, W i) ℂ) :
    dropRight (state (Finset.notMem_empty i) p q v) = siteState v i := by
  let L := fun j => (1 : Sq (W j))
  have hL (j : I) : Frame (L j) := by rw [frame_iff]; simp [L]
  have e := state_eq (Finset.notMem_empty i) p q (1 : Sq A) L v hL
  have g : across L = 1 := across_one
  rw [g, transpose_one, Matrix.one_mul, Matrix.mul_one] at e
  rw [e,right_image _ _ (sub_frame p L hL),inFrames,show L i = 1 from rfl,
    one_kronecker_one,conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
  rfl

theorem site_frame [Fintype B] [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
    (a : ∀ i, Bundle (W i)) (G : Matrix A B ℂ) (L : ∀ i, Matrix (W i) (U i) ℂ)
    (v : Matrix B (∀ i, U i) ℂ) (l : ∀ i, Frame (L i)) (i : I) :
    siteState (G * v * (across L)ᵀ) i = inFrames G (L i) (siteState v i) := by
  let p := Packing.choose (fun j : (∅ : Finset I) => a j.val)
  let q := Packing.choose (fun j : {m // m ∉ insert i (∅ : Finset I)} => a j.val)
  rw [← right_empty i p q, state_eq _ p q G L v l, right_image _ _ (sub_frame p L l)]
  rfl

theorem Full.link (h : Full k Γ z a w E f) (i : I) :
    PairFamily k Γ z a (w i) E (fun t => siteState (f t) i) := by
  let p := Packing.choose (fun j : (∅ : Finset I) => w j.val)
  let q := Packing.choose (fun j : {m // m ∉ insert i (∅ : Finset I)} => w j.val)
  simpa only [right_empty] using h.left (Finset.notMem_empty i) p q

end Holant.Layout
