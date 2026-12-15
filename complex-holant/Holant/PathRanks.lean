import Holant.PathExit

/-! # Rank at both open ends after extending a string -/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Layout.Path
open Classical Replica Residual

variable {J P A D : Type} [DecidableEq J] [Fintype J] {V : J → Type}
    [Fintype P] [DecidableEq P] [∀ j, Fintype (V j)]

theorem turn_left {f : Matrix P (∀ i, V i) ℂ} (i : J) (h : IsUnit (f*fᴴ)) :
    IsUnit (Join.flatten (turn f i) * (Join.flatten (turn f i))ᴴ) := by
  apply (row_full_iff _).mpr
  intro X Y e
  apply (row_full_iff _).mp h
  ext p z
  rw [← putSite_all i z]
  exact congrArg (fun M => M p (fun j => z j.val,z i)) e

variable [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
    {L : Matrix (P × A) D ℂ} {R : Matrix (∀ j, V j) D ℂ}

omit [DecidableEq A] [DecidableEq P] in
theorem turn_right [∀ j, DecidableEq (V j)] (j : J) (hl : ColumnFull L)
    (hu : IsUnit (Join.flatten (sliceSite R j) * (Join.flatten (sliceSite R j))ᴴ)) :
    ColumnFull (turn (Join.row (L * Rᵀ)) (some j)) := by
  apply ColumnFull.of_marginal
  apply (row_full_iff _).mpr
  intro X Y e
  apply (row_full_iff _).mp ((Join.preserves hl).mpr hu)
  ext a ⟨z,p,h⟩
  let v : ∀ i, Others (Join.At A V) (some j) i
    | ⟨none,_⟩ => h
    | ⟨some i,hi⟩ => z ⟨i,fun he => hi (congrArg some he)⟩
  have he (b : V j) : Join.rest (putSite (some j) b v) = putSite j b z := by
    funext i
    by_cases g : i = j
    · subst i
      simp [putSite,Join.rest]
    simp [putSite,Join.rest,g,v]
  have hm (b : V j) :
      (turn (Join.row (L * Rᵀ)) (some j))ᵀ b (p,v) =
        Join.flatten (sliceSite R j * Lᵀ) b (z,p,h) := by
    simp only [turn,transpose_apply,of_apply,Join.row,he,Join.flatten,sliceSite]
    rw [← transpose_apply (_ * Lᵀ),transpose_mul,transpose_transpose]
    simp [putSite,mul_apply,v]
  have hh := congrArg (fun M => M a (p,v)) e
  simp only [mul_apply,hm] at hh
  exact hh

end Holant.Layout.Path
