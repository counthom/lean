import Holant.MatchedBasis
import Holant.SlotFrames

/-!
# The converters and their conditional exchange

Matched columns carry the multiplicity frames. The proof checks the
retraction, its image, each individual sector and the conditional exchange
on the entire space, including unequal labels.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.MatrixSystem
open Classical Unfold

variable {A : Type} [Fintype A] [DecidableEq A] {S : Subalgebra ℂ (Sq A)}
  (d : MatrixSystem S)

def pack : Matrix A (Both d.parts) ℂ :=
  ∑ x, ∑ i, d.slot x i * (inc d.parts x i)ᵀ

def unpack : Matrix (Both d.parts) A ℂ :=
  ∑ x, ∑ i, inc d.parts x i * d.read x i

theorem pack_inc (x i) : d.pack * inc d.parts x i = d.slot x i := by
  rw [pack,Matrix.sum_mul,Fintype.sum_eq_single x]
  · rw [Matrix.sum_mul,Fintype.sum_eq_single i,Matrix.mul_assoc,inc_same,Matrix.mul_one]
    intro j hj
    rw [Matrix.mul_assoc,inc_other _ _ _ _ hj,Matrix.mul_zero]
  · intro y hy
    rw [Matrix.sum_mul]
    exact Finset.sum_eq_zero fun j _ => by
      rw [Matrix.mul_assoc,inc_off _ _ _ _ _ hy,Matrix.mul_zero]

theorem inc_unpack (x i) : (inc d.parts x i)ᵀ * d.unpack = d.read x i := by
  rw [unpack,Matrix.mul_sum,Fintype.sum_eq_single x]
  · rw [Matrix.mul_sum,Fintype.sum_eq_single i,← Matrix.mul_assoc,inc_same,Matrix.one_mul]
    intro j hj
    rw [← Matrix.mul_assoc,inc_other _ _ _ _ hj.symm,Matrix.zero_mul]
  · intro y hy
    rw [Matrix.mul_sum]
    exact Finset.sum_eq_zero fun j _ => by
      rw [← Matrix.mul_assoc,inc_off _ _ _ _ _ hy.symm,Matrix.zero_mul]

theorem unpack_slot (x i) : d.unpack * d.slot x i = inc d.parts x i := by
  rw [unpack,Matrix.sum_mul,Fintype.sum_eq_single x]
  · rw [Matrix.sum_mul,Fintype.sum_eq_single i,Matrix.mul_assoc,d.read_slot,Matrix.mul_one]
    intro j hj
    rw [Matrix.mul_assoc,d.read_other _ _ _ hj,Matrix.mul_zero]
  · intro y hy
    rw [Matrix.sum_mul]
    exact Finset.sum_eq_zero fun j _ => by
      rw [Matrix.mul_assoc,d.read_off _ _ _ _ hy,Matrix.mul_zero]

theorem pack_unpack : d.pack * d.unpack = 1 := by
  rw [unpack,Matrix.mul_sum,← d.total]
  exact Finset.sum_congr rfl fun x _ => by
    rw [Matrix.mul_sum,d.central_eq]
    exact Finset.sum_congr rfl fun i _ => by rw [← Matrix.mul_assoc,d.pack_inc,d.slot_read]

theorem unpack_pack :
    d.unpack * d.pack = ∑ x, pl d.parts x ⊗ₖ pr d.parts x := by
  rw [pack,Matrix.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by
    rw [Matrix.mul_sum,matched]
    exact Finset.sum_congr rfl fun i _ => by rw [← Matrix.mul_assoc,d.unpack_slot,unitAt]

theorem pack_unit (x i j) :
    d.pack * unitAt d.parts x i j * d.unpack = d.E x i j := by
  rw [unitAt,← Matrix.mul_assoc,d.pack_inc,Matrix.mul_assoc,d.inc_unpack,d.slot_read]

theorem pack_sector (x) :
    d.pack * (pl d.parts x ⊗ₖ pr d.parts x) * d.unpack = d.central x := by
  rw [matched,Matrix.mul_sum,Matrix.sum_mul,d.central_eq]
  exact Finset.sum_congr rfl fun i _ => d.pack_unit _ _ _

def code : Unfold.Code d.parts d.central :=
  ⟨d.pack,d.unpack,by rw [d.pack_unpack]; ext; simp [one_apply],d.unpack_pack,d.pack_sector⟩

theorem code_exchange : d.code.conditional = d.exchange (fun _ => 1) := by
  change (d.pack ⊗ₖ d.pack) * Unfold.exchange d.parts *
    (d.unpack ⊗ₖ d.unpack) = _
  rw [Unfold.exchange_eq]
  simp only [Matrix.mul_sum,Matrix.sum_mul,← mul_kronecker_mul,d.pack_unit,exchange,one_smul]

theorem smaller (hu : ∃ x, 1 < Fintype.card (d.parts.U x))
    (hw : ∃ x, 1 < Fintype.card (d.parts.W x)) :
    Fintype.card (Left d.parts) < Fintype.card A ∧
    Fintype.card (Right d.parts) < Fintype.card A := by
  rw [d.card_eq]
  unfold Left Right
  rw [Fintype.card_sigma,Fintype.card_sigma]
  obtain ⟨x,hx⟩ := hu
  obtain ⟨y,hy⟩ := hw
  let : ∀ z, Nonempty (d.parts.W z) := d.parts.neW
  constructor
  · exact Finset.sum_lt_sum (fun z _ => Nat.le_mul_of_pos_right _ Fintype.card_pos)
      ⟨y,Finset.mem_univ _,by simpa only [mul_one] using
        Nat.mul_lt_mul_of_pos_left hy (Fintype.card_pos (α := d.D y))⟩
  · exact Finset.sum_lt_sum (fun z _ => Nat.le_mul_of_pos_left _ Fintype.card_pos)
      ⟨x,Finset.mem_univ _,by simpa only [one_mul] using
        Nat.mul_lt_mul_of_pos_right hx (Fintype.card_pos (α := d.parts.W x))⟩

end Holant.MatrixSystem
