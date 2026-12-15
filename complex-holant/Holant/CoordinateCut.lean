import Holant.ConeOps
import Holant.FixedSupport
import Holant.Nonnegative

/-! # Exact coordinate supports for families of diagrams -/

open Matrix
noncomputable section
namespace Holant.Cut
open Classical

variable {A : Type} [DecidableEq A] (p : A → Prop)

def E := embed (@Subtype.val A p)
def Q : Sq A := diagonal (fun i => if p i then 1 else 0)

theorem over (k : Subfield ℂ) : Over k (Q p) := by
  intro i j
  simp only [Q,diagonal_apply]
  split_ifs <;> simp

theorem E_over (k : Subfield ℂ) : Over k (E p) ∧ Over k (E p)ᴴ :=
  embed_over k _

variable [Fintype A]

theorem retract : (E p)ᴴ * E p = 1 :=
  (embed_frame (e := @Subtype.val A p) Subtype.val_injective).eq

theorem project : E p * (E p)ᴴ = Q p := by
  ext i j
  rw [mul_apply,Q,diagonal_apply]
  by_cases h : p i
  · rw [Fintype.sum_eq_single (⟨i,h⟩ : Subtype p)]
    · simp [E,embed,h,eq_comm]
    · intro t ht
      have hh : i ≠ t.val := fun he => ht (Subtype.ext he.symm)
      simp [E,embed,hh]
  · have hh (t : Subtype p) : i ≠ t.val := fun he => h (he.symm ▸ t.property)
    simp [E,embed,hh,h]

theorem restrict (M : Sq A) : (E p)ᴴ*M*E p = M.submatrix Subtype.val Subtype.val :=
  embed_restrict _ _

theorem back {M : Sq A} (h : ∀ i j, M i j ≠ 0 → p i ∧ p j) :
    M = E p*((E p)ᴴ*M*E p)*(E p)ᴴ := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,project,Matrix.mul_assoc,project]
  ext i j
  simp only [Q,Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases he : M i j = 0
  · simp [he]
  obtain ⟨hi,hj⟩ := h i j he
  simp [hi,hj]

theorem diag_unit {y : A → ℂ} (h : ∀ i, p i → y i ≠ 0) :
    IsUnit ((E p)ᴴ * diagonal y * E p) := by
  rw [restrict,submatrix_diagonal _ _ Subtype.val_injective,isUnit_diagonal,Pi.isUnit_iff]
  exact fun i => isUnit_iff_ne_zero.mpr (h i i.property)

theorem diag_off {y : A → ℂ} (h : ∀ i, y i ≠ 0 → p i) :
    diagonal y = E p*((E p)ᴴ*diagonal y*E p)*(E p)ᴴ := by
  apply back
  intro i j hh
  by_cases he : i = j
  · subst j
    rw [diagonal_apply_eq] at hh
    exact ⟨h i hh,h i hh⟩
  exact (hh (diagonal_apply_ne _ he)).elim

variable {k : Subfield ℂ} {Γ : Menu} {a : Bundle A} {M : Sq A}

theorem projection (h : Has k Γ a M) (hg : Γ.over k)
    (hs : ∀ i j, M i j ≠ 0 → p i ∧ p j) (hu : IsUnit ((E p)ᴴ*M*E p)) :
    Admits k Γ a a (Q p) := by
  let N := (E p)ᴴ*M*E p
  let U := N*(E p)ᴴ
  have he : U*E p = N := by unfold U; rw [Matrix.mul_assoc,retract,Matrix.mul_one]
  have ho : Over k U := (((E_over p k).2.mul (HasMap.over h hg)).mul
    (E_over p k).1).mul (E_over p k).2
  have ht : Admits k Γ a a (E p * U) := by
    unfold U N
    rw [← Matrix.mul_assoc,← back p hs]
    exact HasMap.admits h
  have hv := ht.project (E_over p k).1 ho (by rw [he]; exact hu)
  have hc : N⁻¹ * N = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hu)
  rw [he,show U = N*(E p)ᴴ from rfl,← Matrix.mul_assoc (N⁻¹),hc,
    Matrix.one_mul,project] at hv
  exact hv

end Holant.Cut
