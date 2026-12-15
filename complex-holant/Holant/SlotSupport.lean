import Holant.EdgeEncoding

/-! # Simultaneously restricting all slots to their supports -/

open Matrix
noncomputable section
namespace Holant.Layout.Compression
open Classical Replica Residual

variable {I : Type} [Fintype I] [DecidableEq I] {U D : I → Type}
    [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    {v : (∀ i, U i) → ℂ} {L : ∀ i, Matrix (U i) (D i) ℂ}

theorem axis_fixes (i : I) (P : Sq (U i)) (h : P * slotGram v i = slotGram v i) :
    axis i P *ᵥ v = v := by
  have g : P * rowAt v i = rowAt v i :=
    (gram_drop (h.trans (Matrix.one_mul _).symm)).trans (Matrix.one_mul _)
  funext x
  have r := congrArg (fun M => M (x i) (fun j => x j.val)) g
  simp only [Matrix.mul_apply,rowAt,of_apply,putSite_all] at r
  rw [axis_action]
  have e (a : U i) : Function.update x i a = putSite i a (fun j => x j.val) := by
    simpa only [putSite_all] using putSite_update i (x i) (fun j => x j.val) a
  simpa only [e] using r

theorem across_fixes (P : ∀ i, Sq (U i)) (h : ∀ i, P i * slotGram v i = slotGram v i) :
    across P *ᵥ v = v := by
  let T (s : Finset I) (i : I) := if i ∈ s then P i else 1
  suffices a : ∀ s, across (T s) *ᵥ v = v by simpa [T] using a Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [T,Finset.notMem_empty,ite_false,across_one,one_mulVec]
  | @insert i s hi ih =>
    have e : across (T (insert i s)) = axis i (P i) * across (T s) := by
      ext x y
      rw [axis_across,show T s i = 1 from ite_eq_right hi,Matrix.mul_one,across,of_apply,
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        show T (insert i s) i = P i from ite_eq_left (Finset.mem_insert_self _ _)]
      congr 1
      exact Finset.prod_congr rfl fun j hj => by simp [T,(Finset.mem_erase.mp hj).1]
    rw [e,← mulVec_mulVec,ih,axis_fixes i _ (h i)]

omit [∀ i, DecidableEq (D i)] in
theorem unpack (h : ∀ i, L i * (L i)ᴴ * slotGram v i = slotGram v i) :
    across L *ᵥ ((across L)ᴴ *ᵥ v) = v := by
  rw [mulVec_mulVec,across_adjoint,across_mul]
  exact across_fixes _ h

omit [∀ i, DecidableEq (U i)] in
theorem slotGram_restrict (f : ∀ i, Frame (L i)) (z : (∀ i, D i) → ℂ) (i : I) :
    restrictGate (L i) (slotGram (across L *ᵥ z) i) = slotGram z i := by
  have g : Frame (exceptAt L i) := across_frame (fun j => f j.val)
  rw [slotGram,slotGram,row_frame,gram_in_frames _ g,(f i).restrict_extend]

end Holant.Layout.Compression
