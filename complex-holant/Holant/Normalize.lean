import Holant.Paired

/-! # Balancing a gate on its two marginal supports -/

open Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Holant
open Classical

variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I] [DecidableEq A] [DecidableEq B]

/-- Fourth root of a marginal. -/
def quarter (M : Sq A) := CFC.sqrt (CFC.sqrt M)

theorem quarter_pos {M : Sq A} (h : M.PosDef) : (quarter M).PosDef :=
  pd_sqrt (pd_sqrt h)

theorem whiten_root {M : Sq A} (h : M.PosDef) :
    (quarter M)⁻¹ * CFC.sqrt M * (quarter M)⁻¹ = 1 := by
  have he : quarter M * quarter M = CFC.sqrt M := pd_sqrt_mul_self (pd_sqrt h)
  conv_lhs => arg 1; arg 2; rw [← he]
  rw [← Matrix.mul_assoc, pd_inv_mul (quarter_pos h), Matrix.one_mul, pd_mul_inv (quarter_pos h)]

theorem whiten_marginal {M : Sq A} (h : M.PosDef) :
    (quarter M)⁻¹ * M * (quarter M)⁻¹ = CFC.sqrt M := by
  have he : quarter M * quarter M = CFC.sqrt M := pd_sqrt_mul_self (pd_sqrt h)
  have he' : (quarter M * quarter M) * (quarter M * quarter M) = M := by
    rw [he, pd_sqrt_mul_self h]
  conv_lhs => arg 1; arg 2; rw [← he']
  simp only [← Matrix.mul_assoc, pd_inv_mul (quarter_pos h), Matrix.one_mul]
  rw [Matrix.mul_assoc, pd_mul_inv (quarter_pos h),
    Matrix.mul_one, he]

def marginalA (F : I → Matrix B A ℂ) : Sq A := act (kraus F)ᴴ 1
def marginalB (F : I → Matrix B A ℂ) : Sq B := act (kraus F) 1

def normalized (F : I → Matrix B A ℂ) (i : I) : Matrix B A ℂ :=
  (quarter (marginalB F))⁻¹ * F i * (quarter (marginalA F))⁻¹

variable {F : I → Matrix B A ℂ}

omit [DecidableEq A] in
theorem marginalA_psd (F : I → Matrix B A ℂ) : (marginalA F).PosSemidef := by
  rw [marginalA, kraus_adj]; exact kraus_psd _ .one

omit [DecidableEq B] in
theorem marginalB_psd (F : I → Matrix B A ℂ) : (marginalB F).PosSemidef :=
  kraus_psd _ .one

theorem normalized_eq (F : I → Matrix B A ℂ) :
    kraus (normalized F) = sandwich (quarter (marginalB F))⁻¹ * kraus F *
      sandwich (quarter (marginalA F))⁻¹ := (kraus_sandwich ..).symm

theorem normalized_balanced (ha : (marginalA F).PosDef) (hb : (marginalB F).PosDef) :
    Balanced (normalized F) (CFC.sqrt (marginalA F)) (CFC.sqrt (marginalB F)) := by
  refine ⟨pd_sqrt ha, pd_sqrt hb, ?_, ?_⟩
  · rw [normalized_eq, act_mul, act_mul, act_sandwich, act_sandwich, (quarter_pos ha).inv.isHermitian.eq,
      whiten_root ha, (quarter_pos hb).inv.isHermitian.eq]
    exact whiten_marginal hb
  · rw [normalized_eq, conjTranspose_mul, conjTranspose_mul, sandwich_adj, sandwich_adj,
      (quarter_pos ha).inv.isHermitian.eq, (quarter_pos hb).inv.isHermitian.eq,
      act_mul, act_mul, act_sandwich, act_sandwich, (quarter_pos hb).inv.isHermitian.eq,
      whiten_root hb, (quarter_pos ha).inv.isHermitian.eq]
    exact whiten_marginal ha

theorem undo_normalization (ha : (marginalA F).PosDef) (hb : (marginalB F).PosDef) :
    sandwich (quarter (marginalB F)) * kraus (normalized F) *
      sandwich (quarter (marginalA F)) = kraus F := by
  rw [kraus_sandwich]
  congr 1
  funext i
  simp only [normalized, ← Matrix.mul_assoc, pd_mul_inv (quarter_pos hb), Matrix.one_mul,
    Matrix.mul_assoc (F i) _ (quarter (marginalA F)), pd_inv_mul (quarter_pos ha), Matrix.mul_one]

/-- The two marginal identities of the Kraus decomposition of a positive gate. -/
theorem margins_of_transfer {R : Sq (A × B)} (h : R.PosSemidef) :
    act (transfer R)ᴴ 1 = marginalA (slices (CFC.sqrt R)) ∧
    act (transfer R) 1 = marginalB (slices (CFC.sqrt R)) := by
  rw [transfer_pos h]
  exact ⟨rfl,rfl⟩

end Holant
