import Holant.MeasurementSectorMixed
import Holant.MeasurementSiteOperations
import Holant.Swap

/-!
# Physical reorderings in arbitrary disjoint coordinates

The second factor of a sector may be described in an arbitrary complex
basis. The three reorderings below use only permutations of physical slots.
The adjoint identity uses Hermitian symmetry in the small matrix space.
-/

namespace Holant.Measurement
open Matrix
open scoped Kronecker
noncomputable section

variable {W B A I : Type} {D : B → Type}
  {k : Subfield ℂ} {Γ : Menu} {a : Bundle I} {w : Bundle W}

def bend (M : Sq (W × W)) : Super W W :=
  of fun x y => M (x.1, y.2) (y.1, x.2)

def reversePair (M : Sq (W × W)) : Sq (W × W) :=
  M.submatrix Prod.swap Prod.swap

theorem Exposed.bend {F : I → Sq (W × W)} (h : Exposed k Γ a (w ⊙ₕ w) F) :
    Exposed k Γ a (ends w) (fun i => bend (F i)) :=
  h.uncouple.shuffle_order

theorem Exposed.reversePair {F : I → Sq (W × W)} (h : Exposed k Γ a (w ⊙ₕ w) F) :
    Exposed k Γ a (w ⊙ₕ w) (fun i => reversePair (F i)) :=
  h.on_slots (.comm _ _)

theorem bend_realigned (P : Super A A) : bend (realigned P) = shuffle P := rfl

theorem bend_reverse_realigned {P : Super A A} (h : P.IsHermitian) :
    bend (reversePair (realigned P)) = (shuffle P)ᴴ := by
  ext ⟨i, j⟩ ⟨r, l⟩
  exact (congrArg (fun M => M (l, j) (r, i)) h.eq).symm

theorem bend_kron (X Y : Sq W) : bend (X ⊗ₖ Y) = X ⊗ₖ Yᵀ := rfl

theorem reverse_kron (X Y : Sq W) : reversePair (X ⊗ₖ Y) = Y ⊗ₖ X := by
  ext ⟨i, j⟩ ⟨k, l⟩
  exact mul_comm _ _

theorem kron_induction [Fintype A] {C : Sq (A × A) → Prop} (M : Sq (A × A))
    (zero : C 0) (add : ∀ X Y, C X → C Y → C (X + Y)) (kron : ∀ X Y, C (X ⊗ₖ Y)) : C M := by
  classical
  induction M using Matrix.induction_on' with
  | h_zero => exact zero
  | h_add M N hm hn => exact add _ _ hm hn
  | h_std_basis i j z =>
    obtain ⟨i, p⟩ := i
    obtain ⟨j, q⟩ := j
    have h : (single i j z ⊗ₖ single p q 1) = single (i, p) (j, q) z := by
      exact (single_kronecker_single i j p q z 1).trans (by rw [mul_one])
    rw [← h]
    exact kron _ _

namespace Corners
variable [Fintype W] [∀ b, DecidableEq (D b)] (S : Corners W D)

def pairSpace : Corners (W × W) (fun b => D b × D b) where
  put b := S.put b ⊗ₖ S.put b
  read b := S.read b ⊗ₖ S.read b
  same b := by rw [← mul_kronecker_mul, S.same, one_kronecker_one]
  other b c h := by rw [← mul_kronecker_mul, S.other b c h, zero_kronecker]

variable [∀ b, Fintype (D b)]

theorem pair_kron (b : B) (X Y : Sq (D b)) :
    S.pairSpace.into b (X ⊗ₖ Y) = S.into b X ⊗ₖ S.into b Y := by
  simp only [pairSpace, into, ← mul_kronecker_mul]

theorem realigned_into (b : B) (P : Super (D b) (D b)) :
    realigned (S.matrixSpace.into b P) = S.pairSpace.into b (realigned P) := by
  induction P using Matrix.induction_on' with
  | h_zero =>
    have hz : realigned (0 : Super (D b) (D b)) = 0 := rfl
    rw [into_zero, hz, into_zero]
    rfl
  | h_add M N hm hn =>
    have ha {X : Type} (P Q : Super X X) : realigned (P + Q) = realigned P + realigned Q := rfl
    simp only [into, ha, Matrix.mul_add, Matrix.add_mul] at hm hn ⊢
    rw [hm, hn]
  | h_std_basis i j z =>
    obtain ⟨i, p⟩ := i
    obtain ⟨j, q⟩ := j
    rw [single_outer, realigned_outer, S.pair_kron]
    have hh : (((S.put b)ᵀ)ᴴ)ᵀ = (S.put b)ᴴ := rfl
    simp only [into, matrixSpace, mul_outer, outer_mul, conjTranspose_kronecker,
      act_kron, transpose_transpose, hh, realigned_outer,
      conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem bend_into (b : B) (P : Sq (D b × D b)) :
    bend (S.pairSpace.into b P) = S.matrixSpace.into b (bend P) := by
  induction P using kron_induction with
  | zero =>
    have hz : bend (0 : Sq (D b × D b)) = 0 := rfl
    rw [into_zero, hz, into_zero]
    rfl
  | add M N hm hn =>
    have ha {X : Type} (P Q : Sq (X × X)) : bend (P + Q) = bend P + bend Q := rfl
    simp only [into, ha, Matrix.mul_add, Matrix.add_mul] at hm hn ⊢
    rw [hm, hn]
  | kron X Y =>
    rw [S.pair_kron, bend_kron, bend_kron]
    simp only [matrixSpace, into, ← mul_kronecker_mul, transpose_mul, Matrix.mul_assoc]

theorem reverse_into (b : B) (P : Sq (D b × D b)) :
    reversePair (S.pairSpace.into b P) = S.pairSpace.into b (reversePair P) := by
  induction P using kron_induction with
  | zero =>
    have hz : reversePair (0 : Sq (D b × D b)) = 0 := rfl
    rw [into_zero, hz, into_zero]
    rfl
  | add M N hm hn =>
    have ha {X : Type} (P Q : Sq (X × X)) :
        reversePair (P + Q) = reversePair P + reversePair Q := rfl
    simp only [into, ha, Matrix.mul_add, Matrix.add_mul] at hm hn ⊢
    rw [hm, hn]
  | kron X Y => rw [S.pair_kron, reverse_kron, reverse_kron, S.pair_kron]

end Corners
end
end Holant.Measurement
