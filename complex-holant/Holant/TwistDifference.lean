import Holant.MeasurementCharacters

/-!
# The annihilator of the fixed subgroup

A double character sum solves the twisted difference equation.
It applies directly to the whole product of the measured ray groups.
-/

open Matrix
noncomputable section
namespace Holant.Measurement.Pairing
open Classical
variable {G : Type} [CommGroup G] [Fintype G] (P : Pairing G)
    (f : Equiv.Perm G) (invariant : ∀ x y, P.χ (f x) (f y) = P.χ x y)

include invariant in
theorem difference {a : G} (h : ∀ x, f x = x → P.χ x a = 1) :
    ∃ b, a = b * (f b)⁻¹ := by
  let S := Finset.univ.filter fun x => f x = x
  have one : f 1 = 1 := by
    apply P.left_kernel
    intro x
    obtain ⟨y,rfl⟩ := f.surjective x
    rw [invariant,P.one_left]
  have e : (∑ x, ∑ b, P.χ (f x) (a * f b * b⁻¹)) = S.card * (Fintype.card G : ℂ) := by
    calc
      _ = ∑ x, if f x = x then (Fintype.card G : ℂ) else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [P.mul_right,invariant,mul_assoc,← Finset.mul_sum,P.orthogonal]
        by_cases m : f x = x
        · rw [m,(h x m),one_mul,ite_eq_left rfl]
        rw [ite_eq_right m,ite_eq_right (Ne.symm m),mul_zero]
      _ = _ := by rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have n : (S.card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (show S.Nonempty from ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,one⟩⟩)).ne'
  by_contra v
  apply mul_ne_zero n (show (Fintype.card G : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := G)))
  rw [← e,Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ => (Equiv.sum_comp f (fun x => P.χ x (a * f b * b⁻¹))).trans ?_
  apply P.column_zero
  exact fun l => v ⟨b,(eq_mul_inv_iff_mul_eq.mpr (mul_inv_eq_one.mp l))⟩

end Holant.Measurement.Pairing
