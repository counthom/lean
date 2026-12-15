import Holant.TargetPair

/-!
# The doubled test uses the same marginal reading as the ordinary test

Realigning the weighted output makes the total at a word equal to its
diagonal joint contraction. Its invertibility follows from the ordinary
test with the whole spectator space.
-/

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Holant.PairFamily
open Classical Replica Residual

variable {A B C S U W Z : Type} {k : Subfield ℂ} {Γ : Menu}
  {a : Bundle A} {b : Bundle B} {c : Bundle C} {z : Bundle Z}
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
  [Fintype Z] [DecidableEq Z] {V : S → Type}
  [∀ s, Fintype (V s)] [∀ s, DecidableEq (V s)] [∀ s, Nonempty (V s)]
  {R : Z → Sq (A × B × C)} {E : ∀ s, Matrix A (V s) ℂ}
  (h : PairFamily k Γ z a (b ⊙ₕ c) E R) (q : SlotControl k Γ a E)

include h q

theorem doubled [Fintype U] [Fintype W] {F : Matrix B U ℂ} {G : Matrix C W ℂ}
    {s : S} {t : Z} {H : Sq (V s × U × W)}
    (f : Frame F) (g : Frame G) (e : R t = inFrames (E s) (F ⊗ₖ G) H)
    (u : IsUnit (partialLeft H)) : DoubledTest H := by
  let T (i : Z) := doubleState (R i)
  have hc := h.cone.doubled_cone q.stable (copies_of_alphabet h.labels)
  have ht (i : Z) : (T i).PosSemidef := posSemidef_self_mul_conjTranspose _
  let Y := fun r => E r ⊗ₖ E r
  let w := MarginalRead.cross k Γ a
  have cv (r : S) : ∃ i, IsUnit (restrictGate (Y r) (w.map (partialLeft (T i)))) := by
    obtain ⟨i,hi⟩ := h.diagonal_cover q r
    refine ⟨i,?_⟩
    rw [show T i = doubleState (R i) from rfl,double_partial]
    exact hi
  have he : T t = inFrames (sandwich (E s)) (sandwich F) (doubleState H) := by
    rw [show T t = doubleState (R t) from rfl,e,double_in_frames _ _ g]
  have hw : w.Faithful (Y s) (partialLeft (T t)) := by
    rw [he,partial_frame f.sandwich_frame,double_partial]
    exact MarginalRead.faithful_cross (q.frame s) (h.unit q (f.kron g) e u)
  have hh := hc.single q.stable h.labels ht q.second w
    (fun r => (q.frame r).kron (q.frame r)) q.two cv hw
  change SingleBlock (T t) at hh
  rw [he] at hh
  exact (hh.restrict (q.frame s).sandwich_frame f.sandwich_frame).doubled

end Holant.PairFamily
