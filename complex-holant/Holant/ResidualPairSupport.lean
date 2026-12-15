import Holant.ResidualSectorFrame

/-!
# Full one-slot marginals fill the sector frames

We allow arbitrary dimensions on the two slots, and trace the
second slot before testing the support of the frame on the first.
-/

namespace Holant
open Matrix Classical
open scoped Kronecker
noncomputable section

variable {A B D E I : Type}

namespace Residual

theorem swap_kron (L : Matrix A D ℂ) (R : Matrix B E ℂ) :
    (L ⊗ₖ R).submatrix Prod.swap Prod.swap = R ⊗ₖ L := by
  ext
  simp [mul_comm]

theorem opposite_kron (L : Sq A) (R : Sq B) : opposite (L ⊗ₖ R) = R ⊗ₖ L := swap_kron _ _

theorem opposite_frames [Fintype D] [Fintype E] (L : Matrix A D ℂ) (R : Matrix B E ℂ)
    (H : Sq (D × E)) : opposite (inFrames L R H) = inFrames R L (opposite H) := by
  have he (X : Matrix (A × B) (D × E) ℂ) (Y : Matrix (D × E) (A × B) ℂ) :
      opposite (X * Y) = X.submatrix Prod.swap Prod.swap * Y.submatrix Prod.swap Prod.swap :=
    (submatrix_mul_equiv X Y Prod.swap (Equiv.prodComm E D) Prod.swap).symm
  have ht : ((L ⊗ₖ R) * H).submatrix Prod.swap Prod.swap = (R ⊗ₖ L) * opposite H := by
    rw [← submatrix_mul_equiv _ _ Prod.swap (Equiv.prodComm E D) Prod.swap]
    exact congrArg (fun M : Matrix (B × A) (E × D) ℂ => M * opposite H) (swap_kron L R)
  rw [inFrames, he, ht, conjTranspose_kronecker, swap_kron, inFrames, conjTranspose_kronecker]

variable [Fintype A] [Fintype B]

theorem opposite_mul (H K : Sq (A × B)) : opposite (H * K) = opposite H * opposite K :=
  (submatrix_mul_equiv H K Prod.swap (Equiv.prodComm B A) Prod.swap).symm

omit [Fintype A] in
def partialLeft (H : Sq (A × B)) : Sq A := of fun i j => ∑ s, H (i, s) (j, s)

theorem partialLeft_mul [DecidableEq B] (P : Sq A) (H : Sq (A × B)) :
    partialLeft ((P ⊗ₖ 1) * H) = P * partialLeft H := by
  ext i j
  simp [partialLeft, mul_apply, Fintype.sum_prod_type, one_apply, Finset.mul_sum]
  exact Finset.sum_comm

end Residual

namespace PairData
open Residual
variable [Fintype A] [Fintype B] (d : PairData A B)

theorem full_left [DecidableEq A] (h : IsUnit (partialLeft d.gate)) : d.L * d.Lᴴ = 1 := by
  have he : ((d.L * d.Lᴴ) ⊗ₖ (1 : Sq B)) * d.gate = d.gate := by
    rw [gate, mat, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul,
      d.left_frame.left, Matrix.one_mul]
  apply h.mul_left_inj.mp
  rw [Matrix.one_mul, ← partialLeft_mul, he]

theorem full_right [DecidableEq B] (h : IsUnit (partialLeft (opposite d.gate))) :
    d.R * d.Rᴴ = 1 := by
  have he : ((1 : Sq A) ⊗ₖ (d.R * d.Rᴴ)) * d.gate = d.gate := by
    rw [gate, mat, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul,
      d.right_frame.left, Matrix.one_mul]
  apply h.mul_left_inj.mp
  rw [Matrix.one_mul, ← partialLeft_mul, ← opposite_kron, ← opposite_mul, he]

variable [DecidableEq A] [Nonempty A] [Fintype I] {F : I → Sq A}

theorem unique_sector (hf : ReversedTrace F) (hu : IsUnit (partialLeft d.gate))
    (ht : ∀ x, pieceProj d.L x ∈ Set.range F) : Nonempty d.d.X ∧ Subsingleton d.d.X := by
  let : ∀ x, Nonempty (d.d.S x × d.d.U x) := fun x => ⟨d.d.s₀ x, d.d.u₀ x⟩
  have hh := d.full_left hu
  refine ⟨?_, single_sector hf d.left_frame hh ht⟩
  by_contra! h
  rw [← pieceProj_sum, Fintype.sum_empty] at hh
  exact zero_ne_one hh

end PairData
end
end Holant
