import Holant.TargetPair
import Holant.ResidualWordSupports

/-!
# Comparing words without matching their spectator coordinates

Only the two endpoint frames are shared. The two words are read from
independent copies of the alphabet.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant
open Classical Replica Residual

variable {A B I S U Z : Type} {k : Subfield ℂ} {Γ : Menu}
  {a : Bundle A} {b : Bundle B} {z : Bundle Z}
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype Z] [DecidableEq Z] {V : S → Type}
  [∀ s, Fintype (V s)] [∀ s, DecidableEq (V s)] [∀ s, Nonempty (V s)]
  {R : Z → Sq (A × B)} {E : ∀ s, Matrix A (V s) ℂ}

def comparisons (E : ∀ s, Matrix A (V s) ℂ) (R : Z → Sq (A × B)) (s : S) (p : Z × Z) :=
  restrictGate (E s ⊗ₖ E s) (jointCross (R p.1) (R p.2))

namespace PairFamily
variable (h : PairFamily k Γ z a b E R) (q : SlotControl k Γ a E)

include h q in
theorem cross_trace (s : S) : ReversedTrace (comparisons E R s) := by
  have : Nonempty Z := z.nonempty
  have g := copies_of_alphabet h.labels
  refine ControlTest.slices q.two (g.pair g) (h.cone.crossed q.stable g) ?_ s
  intro r
  obtain ⟨i,hi⟩ := h.diagonal_cover q r
  exact jointRanges_of_unit (Set.mem_range_self (i,i)) hi

omit [DecidableEq A] [DecidableEq B] [DecidableEq Z] [Fintype Z] [∀ s, DecidableEq (V s)]
    [∀ s, Nonempty (V s)] in
theorem member [Fintype U] {F : Matrix B U ℂ} {s : S} {i j : Z} {H K : Sq (V s × U)}
    (f : Frame (E s)) (g : Frame F)
    (u : R i = inFrames (E s) F H) (v : R j = inFrames (E s) F K) :
    jointCross H K ∈ Set.range (comparisons E R s) := by
  refine ⟨(i,j),?_⟩
  simp only [comparisons,u,v,jointCross_frames f g]
  exact (f.kron f).restrict_extend _

variable {W : I → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] [∀ i, Nonempty (W i)]
  {F : ∀ i, Matrix B (W i) ℂ}

include h q in
theorem crossed (h' : PairFamily k Γ z b a F (fun t => opposite (R t)))
    (q' : SlotControl k Γ b F) {s : S} {r : I} {i j : Z} {H K : Sq (V s × W r)}
    (u : R i = inFrames (E s) (F r) H) (v : R j = inFrames (E s) (F r) K) :
    Crossed H K := by
  have hu : opposite (R i) = inFrames (F r) (E s) (opposite H) := by rw [u,opposite_frames]
  have hv : opposite (R j) = inFrames (F r) (E s) (opposite K) := by rw [v,opposite_frames]
  refine ⟨Z × Z,Z × Z,inferInstance,inferInstance,_,_,h.cross_trace q s,h'.cross_trace q' r,
    member (q.frame s) (q'.frame r) u u,member (q.frame s) (q'.frame r) u v,?_,?_⟩
  · exact member (R := fun t => opposite (R t)) (i := i) (j := i)
      (q'.frame r) (q.frame s) hu hu
  · exact member (R := fun t => opposite (R t)) (i := j) (j := j)
      (q'.frame r) (q.frame s) hv hv

end PairFamily
end Holant
