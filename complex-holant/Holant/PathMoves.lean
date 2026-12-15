import Holant.PathAdvance

/-!
# Transport along a string is composition

On going through a slot we use the action on the dual space. Thus
transport composes in the usual order without an extra transpose.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Layout.Path
open Classical Replica Residual Function

variable {J P A D : Type} [DecidableEq J] [Fintype J] {V : J → Type}
    [Fintype P] [∀ j, Fintype (V j)]

theorem turn_carries (f : Matrix P (∀ i, V i) ℂ) (i : J) (X : Sq P) (Y : Sq (V i)) :
    Join.Carries (turn f i) X Y ↔
      ∀ p z, (X*f) p z = ∑ a, Y a (z i) * f p (update z i a) := by
  constructor
  · intro h p z
    let r : ∀ l, Others V i l := fun l => z l.val
    have e := congrArg (fun M => M (p,r) (z i)) h
    rw [← Join.flatten_action,mul_apply,mul_apply] at e
    simpa only [Join.flatten,turn,of_apply,r,mul_apply,update_eq_self,
      show ∀ a, putSite i a (fun j => z j.val) = update z i a from fun a => by
        simpa only [putSite_all] using (putSite_update i (z i) (fun j => z j.val) a).symm,
      mul_comm (f p _)] using e
  · intro h
    unfold Join.Carries
    ext ⟨p,z⟩ a
    rw [← Join.flatten_action]
    change (X*f) p (putSite i a z) = _
    rw [h,mul_apply]
    have he : putSite i a z i = a := by simp [putSite]
    rw [he]
    exact Finset.sum_congr rfl fun b _ => by rw [putSite_update,mul_comm]; rfl

theorem turn_reaches (f : Matrix P (∀ i, V i) ℂ) (i : J) (X : Sq P) :
    (∃ Y, Join.Carries (turn f i) X Y) ↔ ToSlot f i X := by
  simp only [turn_carries,ToSlot,Selects]
  exact ⟨fun ⟨Y,h⟩ => ⟨Yᵀ,h⟩,fun ⟨Y,h⟩ => ⟨Yᵀ,h⟩⟩

theorem turn_axis (f : Matrix P (∀ i, V i) ℂ) (i : J) (X : Sq P) (Y : Sq (V i)) :
    Join.Carries (turn f i) X Y ↔ axis i Yᵀ * fᵀ = fᵀ * Xᵀ := by
  have he (z : ∀ i, V i) (p : P) : (axis i Yᵀ * fᵀ) z p =
      ∑ a, Y a (z i) * f p (update z i a) :=
    axis_action i Yᵀ (fun w => fᵀ w p) z
  rw [turn_carries,← transpose_mul]
  constructor
  · intro h
    ext z p
    rw [he,← h]
    rfl
  · intro h p z
    rw [← he,h]
    rfl

variable [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
    {L : Matrix (P × A) D ℂ} {R : Matrix (∀ j, V j) D ℂ}

omit [Fintype D] [DecidableEq D] in
theorem turn_row (M : Matrix (P × A) (∀ i, V i) ℂ) (j : J) (X : Sq P) (Y : Sq (V j)) :
    Join.Carries (turn (Join.row M) (some j)) X Y ↔
      (X ⊗ₖ (1 : Sq A)) * M = M * (axis j Yᵀ)ᵀ := by
  have formula (p : P) (a : A) (z : ∀ i, V i) :
      (M * (axis j Yᵀ)ᵀ) (p,a) z = ∑ u, Y u (z j) * M (p,a) (update z j u) := by
    rw [← transpose_apply (M * _),transpose_mul,transpose_transpose]
    exact axis_action j Yᵀ (fun w => M (p,a) w) z
  rw [turn_carries]
  constructor
  · intro h
    ext ⟨p,a⟩ z
    have hh := h p (Join.fill a z)
    rw [Join.row_action] at hh
    rw [formula]
    refine hh.trans (Finset.sum_congr rfl fun u _ => ?_)
    rw [Join.replace_site]
    rfl
  · intro h p z
    rw [Join.row_action,h,formula]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Join.replace_site]
    rfl

theorem through (hl : ColumnFull L) (hr : ColumnFull R) (j : J) (X : Sq P) (Y : Sq (V j)) :
    Join.Carries (turn (Join.row (L * Rᵀ)) (some j)) X Y ↔
      ∃ K : Sq D, Join.Carries L X K ∧ Join.Carries (turn Rᵀ j) K Y := by
  rw [turn_row,hl.glue hr]
  simp only [turn_axis,transpose_transpose]
  exact ⟨fun h => h.exists,fun ⟨K,h⟩ => ⟨K,h,fun u hu => hl.cancel (hu.1.symm.trans h.1)⟩⟩

end Holant.Layout.Path
