import Holant.ChartRecovery
import Holant.ResidualSlot

/-!
# Single-summand conclusions supply both types of residual tests

These are consequences of the single-summand conclusion. Using a
singleton test at this point does not assert the availability of any
individual sector before deriving that conclusion.
-/

open Matrix
noncomputable section
namespace Holant
open Classical Residual

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [Nonempty A]

theorem Residual.reversed_single (M : Sq A) : ReversedTrace (fun _ : Unit => M) := by
  intro i j
  have g : gram (fun _ : Unit => M) = M*Mᴴ := by simp [gram]
  rw [g,TraceLaw]
  rcases nonsing_inv_cancel_or_zero (M*Mᴴ) with h | h
  · rw [h.2,Matrix.mul_one,trace_one]
    exact (mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')).symm
  · simp [h]

theorem SingleBlock.ordinary {H : Sq (A × B)} (h : SingleBlock H) : OrdinaryTest H := by
  obtain ⟨d,rfl,hs⟩ := h
  refine ⟨Unit,inferInstance,_,reversed_single (d.L*d.Lᴴ),d,rfl,fun x => ?_⟩
  exact ⟨(),(single_piece x).symm⟩

theorem SingleBlock.doubled {H : Sq (A × B × C)}
    (h : SingleBlock (doubleTriple H * (doubleTriple H)ᴴ)) : DoubledTest H := by
  obtain ⟨d,hd,hs⟩ := h
  obtain ⟨W,hw,he⟩ := (purification d.has_left_inverse).mp hd
  refine ⟨Unit,inferInstance,_,reversed_single (realigned (d.L*d.Lᴴ *
    (Residual.doubled H * (Residual.doubled H)ᴴ))),d,W,hw,he,fun x => ?_⟩
  exact ⟨(),by rw [single_piece x]⟩

end Holant
