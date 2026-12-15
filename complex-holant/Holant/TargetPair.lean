import Holant.DoubleCone

/-!
# Ordinary words and two-copy diagonal contractions on a physical slot
-/

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Holant
open Classical Replica Residual

variable {A B C I Z S U : Type} {k : Subfield ℂ} {Γ : Menu}
  {a : Bundle A} {b : Bundle B} {z : Bundle Z}
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype Z] [DecidableEq Z] {V : S → Type}
  [∀ s, Fintype (V s)] [∀ s, DecidableEq (V s)] [∀ s, Nonempty (V s)]
  {R : Z → Sq (A × B)} {E : ∀ s, Matrix A (V s) ℂ}

structure SlotControl (k : Subfield ℂ) (Γ : Menu) (a : Bundle A)
    (E : ∀ s, Matrix A (V s) ℂ) : Prop where
  stable : StableCones k Γ
  first : SquareTest k Γ a.dual
  second : SquareTest k Γ (ends a).dual
  one : ControlTest k Γ a E
  two : ControlTest k Γ (a ⊙ₕ a) (fun s => E s ⊗ₖ E s)
  frame : ∀ s, Frame (E s)

structure PairFamily (k : Subfield ℂ) (Γ : Menu) (z : Bundle Z)
    (a : Bundle A) (b : Bundle B) (E : ∀ s, Matrix A (V s) ℂ) (R : Z → Sq (A × B)) : Prop where
  labels : Alphabet k Γ z
  cone : SliceMap k Γ z (a ⊙ₕ b) (a ⊙ₕ b) R
  positive : ∀ t, (R t).PosSemidef
  full : ∀ s, ∃ (t : Z) (U : Type) (_ : Fintype U) (F : Matrix B U ℂ)
      (H : Sq (V s × U)), Frame F ∧ R t = inFrames (E s) F H ∧ IsUnit (partialLeft H)

namespace PairFamily
variable (h : PairFamily k Γ z a b E R) (q : SlotControl k Γ a E)
include h q

omit [DecidableEq A] [DecidableEq B] [Fintype Z] [DecidableEq Z] [∀ s, Nonempty (V s)] in
theorem cover (s : S) : ∃ t, IsUnit (restrictGate (E s) (partialLeft (R t))) := by
  obtain ⟨t,U,f,F,H,he,ht,hu⟩ := h.full s
  exact ⟨t,by rwa [ht,partial_frame he,(q.frame s).restrict_extend]⟩

variable [Fintype U] {F : Matrix B U ℂ} {s : S} {t : Z} {H : Sq (V s × U)}

theorem single (f : Frame F) (e : R t = inFrames (E s) F H) (u : IsUnit (partialLeft H)) :
    SingleBlock H := by
  have v := h.cone.ordinary q.stable h.labels h.positive q.first q.frame q.one (h.cover q)
    (r := s) (t := t) (N := partialLeft H) (by rw [e,partial_frame f]) u
  rw [e] at v
  exact v.restrict (q.frame s) f

theorem unit (f : Frame F) (e : R t = inFrames (E s) F H) (u : IsUnit (partialLeft H)) :
    IsUnit (jointCross H H) := by
  obtain ⟨p⟩ := (h.single q f e u).ordinary.block u
  exact p.diagonal_unit u

theorem diagonal_cover (s : S) :
    ∃ t, IsUnit (restrictGate (E s ⊗ₖ E s) (jointCross (R t) (R t))) := by
  obtain ⟨t,U,f,F,H,he,ht,hu⟩ := h.full s
  refine ⟨t,?_⟩
  rw [ht,jointCross_frames (q.frame s) he]
  change IsUnit (restrictGate _ (extendBy (E s ⊗ₖ E s) _))
  rw [((q.frame s).kron (q.frame s)).restrict_extend]
  exact h.unit q he ht hu

end PairFamily
end Holant
