import Holant.PhaseTree

/-!
# Restricting the two measurements to one prescribed sector

The complete ambient system need only resolve a proper matched
subspace. On a given sector its lines already sum to the identity.
-/

open Matrix
noncomputable section
namespace Holant.Measurement.Corners
open Classical

variable {B W : Type} {D G : B → Type}
  [Fintype W] [Fintype B] [∀ b, Fintype (D b)] [∀ b, DecidableEq (D b)]
  [∀ b, Fintype (G b)] (S : Corners W D) (P : ∀ b, G b → Sq (D b))

abbrev assembled (x : Σ b, G b) := S.into x.1 (P x.1 x.2)

theorem one_sector (X : ∀ b, Sq (D b)) (b : B) :
    S.into b 1 * ∑ i, S.into i (X i) = S.into b (X b) := by
  rw [Matrix.mul_sum,Finset.sum_eq_single b,S.into_mul,Matrix.one_mul]
  · intro j _ hj
    exact S.into_other (Ne.symm hj) _ _
  simp

theorem on_sector (h : PartialResolution (S.assembled P))
    (ht : ∑ x, S.assembled P x = ∑ b, S.into b 1) (b : B) :
    Resolution (P b) where
  idempotent g := by
    apply S.into_injective b
    rw [← S.into_mul]
    exact h.idempotent ⟨b,g⟩
  disjoint g t he := by
    apply S.into_injective b
    rw [← S.into_mul,S.into_zero]
    exact h.disjoint ⟨b,g⟩ ⟨b,t⟩ (fun e => he (eq_of_heq (Sigma.mk.inj e).2))
  complete := by
    have hs : (∑ i, S.into i (∑ x, P i x)) = ∑ i, S.into i 1 := by
      simp only [S.into_sum]
      rw [Fintype.sum_sigma] at ht
      exact ht
    apply S.into_injective b
    exact (S.one_sector (fun i => ∑ x, P i x) b).symm.trans
      ((congrArg (S.into b 1 * ·) hs).trans (S.one_sector (fun _ => 1) b))
  rank g := by
    have he := h.trace_one ⟨b,g⟩
    change (S.into b (P b g)).trace = 1 at he
    rw [S.into_trace] at he
    apply rank_one_of_idempotent _ he
    apply S.into_injective b
    rw [← S.into_mul]
    exact h.idempotent ⟨b,g⟩

end Holant.Measurement.Corners
