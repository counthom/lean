import Holant.MeasurementBases
import Holant.SlotFrames

/-!
# Sector coordinates from matrix units

The matrix units of a semisimple one-copy algebra determine the disjoint
charts for its simple and multiplicity factors. In these charts the
conditional exchange of the splitting rule is the sum of the exchanges
used in the second basis lemma.
-/

namespace Holant
open Matrix
open scoped Kronecker
noncomputable section

namespace Measurement

theorem swapFirst_units (D T : Type) [Fintype D] [DecidableEq D] [DecidableEq T] :
    swapFirst D T = ∑ i : D, ∑ j : D,
      (single i j (1 : ℂ) ⊗ₖ (1 : Sq T)) ⊗ₖ (single j i 1 ⊗ₖ (1 : Sq T)) := by
  ext ⟨⟨a, i⟩, ⟨b, j⟩⟩ ⟨⟨c, k⟩, ⟨d, l⟩⟩
  simp [swapFirst, flipShared, one_apply, Matrix.sum_apply, single_apply, Prod.mk.injEq,
    mul_ite, ite_and]
  split_ifs <;> simp_all

end Measurement

namespace MatrixSystem
open Measurement Classical
variable {A : Type} [Fintype A] [DecidableEq A] {S : Subalgebra ℂ (Sq A)} (d : MatrixSystem S)

local instance : ∀ x, Nonempty (d.parts.W x) := d.parts.neW

def sectorFrames : Corners A (fun x => d.D x × d.parts.W x) where
  put x := of fun a p => d.slot x p.1 a p.2
  read x := of fun p a => d.read x p.1 p.2 a
  same x := by
    ext ⟨i, p⟩ ⟨j, q⟩
    change (d.read x i * d.slot x j) p q = _
    by_cases h : i = j
    · subst j
      rw [d.read_slot]
      simp [one_apply]
    · rw [d.read_other _ _ _ h]
      simp [one_apply, h]
  other x y h := by
    ext ⟨i, p⟩ ⟨j, q⟩
    change (d.read x i * d.slot y j) p q = _
    rw [d.read_off _ _ _ _ h]
    rfl

theorem sector_unit (x : d.X) (i j : d.D x) :
    d.sectorFrames.into x (single i j 1 ⊗ₖ 1) = d.E x i j := by
  refine Eq.trans ?_ (d.slot_read x i j)
  ext a b
  simp [Corners.into, sectorFrames, mul_apply, Fintype.sum_prod_type,
    single_apply, one_apply, ite_mul, mul_ite, ite_and]

theorem sector_identity (x : d.X) : d.sectorFrames.into x 1 = d.central x := by
  rw [d.central_eq]
  simp_rw [← d.sector_unit]
  change d.sectorFrames.into x 1 = ∑ i, (d.sectorFrames.first x).repr (single i i 1)
  rw [← map_sum, Matrix.sum_single_one, Corners.first_one]

theorem sector_swap (x : d.X) :
    d.sectorFrames.partialSwap x = ∑ i, ∑ j, d.E x i j ⊗ₖ d.E x j i := by
  rw [Corners.partialSwap, swapFirst_units]
  simp only [Corners.into_sum, Corners.pair_kron, d.sector_unit]

theorem exchange_eq_sum :
    d.exchange (fun _ => 1) = ∑ x, d.sectorFrames.partialSwap x := by
  simp only [d.sector_swap, exchange, one_smul]

end MatrixSystem
end
end Holant
