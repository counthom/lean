import Holant.ResidualGroups

/-!
# Products of commuting matrix factors

Matrix units suffice for the lower dimension bound. Products of two
commuting full systems are again a full system, and sandwiching by the
diagonal units proves independence.
-/

namespace Holant.Residual
open Matrix Measurement Classical
noncomputable section

variable {A D E : Type} [Fintype A] [DecidableEq A] [Fintype D]

structure FactorUnits (P : D → D → Sq A) : Prop where
  mul : ∀ i j k, P i j * P j k = P i k
  off : ∀ i j k l, j ≠ k → P i j * P k l = 0
  total : ∑ i, P i i = 1

def factorUnits [DecidableEq D] (T : TraceEmbedding D A) (i j : D) : Sq A := T.repr (single i j 1)

theorem factorUnits_spec [DecidableEq D] (T : TraceEmbedding D A) (hu : T.repr 1 = 1) :
    FactorUnits (factorUnits T) where
  mul i j k := by
    rw [factorUnits, factorUnits, factorUnits, ← T.mul, single_mul_single_same, one_mul]
  off i j k l h := by
    rw [factorUnits, factorUnits, ← T.mul, single_mul_single_of_ne _ _ _ _ h, map_zero]
  total := by
    simp only [factorUnits, ← map_sum, sum_single_one, hu]

namespace FactorUnits
variable {P : D → D → Sq A} (h : FactorUnits P)
include h

theorem product [Fintype E] {Q : E → E → Sq A} (g : FactorUnits Q)
    (hc : ∀ i j k l, P i j * Q k l = Q k l * P i j) :
    FactorUnits (fun i j : D × E => P i.1 j.1 * Q i.2 j.2) := by
  have he (i j k l : D) (a b c d : E) :
      P i j * Q a b * (P k l * Q c d) = P i j * P k l * (Q a b * Q c d) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Q a b), ← hc]
    simp only [Matrix.mul_assoc]
  constructor
  · rintro ⟨i, a⟩ ⟨j, b⟩ ⟨k, c⟩
    rw [he, h.mul, g.mul]
  · rintro ⟨i, a⟩ ⟨j, b⟩ ⟨k, c⟩ ⟨l, d⟩ hn
    rw [he]
    by_cases hj : j = k
    · have hb : b ≠ c := fun hc => hn (Prod.ext hj hc)
      rw [g.off _ _ _ _ hb, Matrix.mul_zero]
    · rw [h.off _ _ _ _ hj, Matrix.zero_mul]
  · rw [Fintype.sum_prod_type]
    simp only [← Matrix.mul_sum, g.total, Matrix.mul_one, h.total]

variable [Nonempty A]

theorem nonzero (i j : D) : P i j ≠ 0 := by
  intro he
  have hz (x : D) : P x x = 0 := by
    rw [← h.mul x j x, ← h.mul x i j, he, Matrix.mul_zero, Matrix.zero_mul]
  have hh := h.total
  simp only [hz, Finset.sum_const_zero] at hh
  exact zero_ne_one hh

theorem independent : LinearIndependent ℂ (fun z : D × D => P z.1 z.2) := by
  apply Fintype.linearIndependent_iff.mpr
  rintro c hc ⟨i, j⟩
  have he := congrArg (fun M => P i i * M * P j j) hc
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_zero,
    Matrix.zero_mul] at he
  rw [Fintype.sum_eq_single (i, j)] at he
  · rw [h.mul, h.mul] at he
    exact (smul_eq_zero.mp he).resolve_right (h.nonzero i j)
  · rintro ⟨k, l⟩ hn
    by_cases hi : i = k
    · have hj : l ≠ j := fun hj => hn (Prod.ext hi.symm hj)
      rw [Matrix.mul_assoc, h.off _ _ _ _ hj, Matrix.mul_zero, smul_zero]
    · rw [h.off _ _ _ _ hi, Matrix.zero_mul, smul_zero]

theorem span_size :
    Module.finrank ℂ (Submodule.span ℂ (Set.range fun z : D × D => P z.1 z.2)) =
      Fintype.card D ^ 2 := by
  rw [finrank_span_eq_card h.independent, Fintype.card_prod, pow_two]

end FactorUnits
end
end Holant.Residual
