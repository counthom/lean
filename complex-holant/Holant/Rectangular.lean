import Holant.Regular

/-!
# Contracting the first input of a three-pair tensor

Every first-input slice is a direct sum of rectangular blocks with
spectators. The two outside factors have one-sided inverses. This
description applies to a rectangular tensor in the ambient spaces.
-/
open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Holant
open Classical

variable {A B C I : Type} [Fintype A] [Fintype B] [Fintype C]

def sliceOne (F : Matrix (A × B) C ℂ) (u : A → ℂ) : Matrix C B ℂ :=
  Matrix.of fun c b => ∑ a, F (a,b) c * u a

theorem Frame.rightInverse {U : Matrix A I ℂ} (h : Frame U) [DecidableEq I] :
    Uᵀ * U.map star = 1 := by
  have he := h.conjugate.eq
  rwa [show (U.map star)ᴴ = Uᵀ by ext; simp] at he

omit [Fintype B] in
theorem Shape.amplified_row (d : Shape) (X : d.Rect) (R : Matrix B d.right ℂ)
    (b : B) (x : d.X) (u : d.U x) (v : d.V x) :
    (d.amplify X * Rᵀ) ⟨x,u,v⟩ b =
      ∑ s, X x u s * R b ⟨x,s,v⟩ := by
  rw [amplify,mul_apply,Fintype.sum_sigma,Fintype.sum_eq_single x]
  · simp [Fintype.sum_prod_type,blockDiagonal'_apply_eq,one_apply]
  · intro y hy
    exact Finset.sum_eq_zero fun j _ => by
      rw [blockDiagonal'_apply_ne _ _ _ (Ne.symm hy),zero_mul]

namespace PairData
variable (D : PairData A B)

def firstBlocks (a : A → ℂ) : D.d.Rect :=
  fun x => Matrix.of fun u s => (D.Lᵀ *ᵥ a) ⟨x,s,u⟩ * (D.p x s * D.q x u)

theorem fill : Function.Surjective D.firstBlocks := by
  intro X
  let g : D.d.left → ℂ := fun z => X z.1 z.2.2 z.2.1 / (D.p z.1 z.2.1 * D.q z.1 z.2.2)
  refine ⟨D.L.map star *ᵥ g,?_⟩
  funext x
  ext u s
  rw [firstBlocks,of_apply,mulVec_mulVec,D.left_frame.rightInverse,one_mulVec]
  exact div_mul_cancel₀ _ (mul_ne_zero (D.hp _ _) (D.hq _ _))

def spectator : Sq D.d.aux := diagonal fun z => D.r z.1 z.2.2

theorem spectator_cancel : Function.Injective fun M : Matrix D.d.aux D.d.right ℂ =>
    D.spectator * M := by
  intro M N he
  ext ⟨x,u,v⟩ j
  have e := congrArg (fun T => T ⟨x,u,v⟩ j) he
  simp only [spectator,diagonal_mul] at e
  exact mul_left_cancel₀ (D.hr _ _) e

def output (W : Matrix C D.d.aux ℂ) := W.map star * D.spectator

theorem cancel_factors {W : Matrix C D.d.aux ℂ} (hw : Frame W) :
    Function.Injective (fun M : Matrix D.d.aux D.d.right ℂ => D.output W * M * D.Rᵀ) := by
  intro M N he
  have eq := congrArg (fun Y => (W.map star)ᴴ * Y * D.R.map star) he
  simp only [output,← Matrix.mul_assoc,hw.conjugate.eq,Matrix.one_mul,
    Matrix.mul_assoc _ D.Rᵀ,D.right_frame.rightInverse,Matrix.mul_one] at eq
  exact D.spectator_cancel eq

theorem firstBlocks_entry (a : A → ℂ) (b : B) (x : D.d.X) (u : D.d.U x) (v : D.d.V x) :
    (D.spectator * D.d.amplify (D.firstBlocks a) * D.Rᵀ) ⟨x,u,v⟩ b =
      ∑ i, D.mat (i,b) ⟨x,u,v⟩ * a i := by
  rw [Matrix.mul_assoc,spectator,diagonal_mul,Shape.amplified_row]
  simp only [firstBlocks,of_apply,mulVec,dotProduct,transpose_apply,D.mat_apply,Finset.sum_mul,
    Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => by ring

omit [Fintype C] in
theorem sliceOne_eq (W : Matrix C D.d.aux ℂ) (a : A → ℂ) :
    sliceOne (D.mat * Wᴴ) a =
      D.output W * D.d.amplify (D.firstBlocks a) * D.Rᵀ := by
  ext c b
  rw [output,Matrix.mul_assoc,Matrix.mul_assoc _ D.spectator,mul_apply]
  change (∑ i, (D.mat * Wᴴ) (i,b) c * a i) = _
  conv_lhs => simp only [mul_apply,conjTranspose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  rintro ⟨x,u,v⟩ _
  rw [← Matrix.mul_assoc D.spectator,D.firstBlocks_entry]
  simp only [Matrix.map_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

end PairData

theorem Triangle.regular {F : Matrix (A × B) B ℂ} (h : Triangle F) (e x : A → ℂ)
    (hl : sliceOne F e * sliceOne F x = sliceOne F x)
    (hr : sliceOne F x * sliceOne F e = sliceOne F x) :
    ∃ y, InnerInverse (sliceOne F x) (sliceOne F y) := by
  obtain ⟨D,W,hw,rfl⟩ := h
  obtain ⟨Y,hy⟩ := D.d.amplifier_inverse (D.firstBlocks x)
  obtain ⟨y,ey⟩ := D.fill (fun i => D.firstBlocks e i * Y i * D.firstBlocks e i)
  refine ⟨y,?_⟩
  simp only [D.sliceOne_eq] at hl hr ⊢
  rw [ey,← D.d.amplifier_mul]
  exact inner_sandwich _ _ hy (D.cancel_factors hw) hl hr

end Holant
