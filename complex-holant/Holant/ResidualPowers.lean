import Holant.ResidualFamily
import Holant.ResidualZariski

/-!
# Inversion on the matched space

These are the Zariski statements used for the inverse in Lemma 13.4. The ambient
matrix lemma also covers a proper supported space by explicit inclusion and retraction.
-/

namespace Holant.Residual
open Matrix MvPolynomial

variable {V W k : Type*} [Field k]

def matrixEntries (M : Matrix V V k) (p : V × V) : k := M p.1 p.2

variable [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem matrix_left_polynomial (A : Matrix V V k) :
    PolynomialMap matrixEntries matrixEntries (fun X => A * X) := by
  rintro ⟨i, j⟩
  refine ⟨∑ l, C (A i l) * X (l, j), fun M => ?_⟩
  simp only [map_sum, map_mul, eval_C, eval_X, matrixEntries, Matrix.mul_apply]

theorem matrix_inverse_mem_powers {A : Matrix V V k} (h : IsUnit A) :
    A⁻¹ ∈ zClosure matrixEntries (Set.range fun n : ℕ => A ^ (n + 1)) := by
  obtain ⟨u, rfl⟩ := h
  have he : (↑u : Matrix V V k)⁻¹ = ↑u⁻¹ := Matrix.inv_eq_right_inv u.mul_inv
  rw [he]
  exact inverse_mem_zClosure_powers matrixEntries matrix_left_polynomial u

omit [DecidableEq V] in
theorem compression_polynomial (L : Matrix W V k) (R : Matrix V W k) :
    PolynomialMap matrixEntries matrixEntries (fun M => L * M * R) := by
  rintro ⟨i, j⟩
  refine ⟨∑ a, (∑ b, C (L i b) * X (b, a)) * C (R a j), fun M => ?_⟩
  simp only [map_sum, map_mul, eval_C, eval_X, matrixEntries, Matrix.mul_apply]

theorem supported_inverse_mem_powers [Fintype W] [DecidableEq W]
    {L : Matrix W V k} {R : Matrix V W k} (hl : R * L = 1)
    {A : Matrix V V k} (h : IsUnit A) :
    L * A⁻¹ * R ∈ zClosure matrixEntries (Set.range fun n : ℕ => (L * A * R) ^ (n + 1)) := by
  apply (compression_polynomial L R).map_zClosure (matrix_inverse_mem_powers h)
  rintro _ ⟨n, rfl⟩
  apply subset_zClosure
  refine ⟨n, ?_⟩
  change (L * A * R) ^ (n + 1) = L * A ^ (n + 1) * R
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ _ (n + 1), ih, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ R L, hl, Matrix.mul_one, Matrix.mul_assoc L, ← pow_succ]

variable {α I J : Type*} {D : α → Type*}
  [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)]

/-- Matrix coordinates with varying sector sizes. -/
def blockEntries (M : Blocks D) (p : Σ a, D a × D a) : ℂ := M p.1 p.2.1 p.2.2

omit [∀ a, DecidableEq (D a)] in
theorem block_left_polynomial (A : Blocks D) :
    PolynomialMap blockEntries blockEntries (fun X => A * X) := by
  rintro ⟨a, i, j⟩
  refine ⟨∑ l, C (A a i l) * X ⟨a, l, j⟩, fun M => ?_⟩
  simp only [map_sum, map_mul, eval_C, eval_X, blockEntries, Pi.mul_apply, Matrix.mul_apply]

theorem block_inverse_mem_powers [Finite α] (B : Blocks D) (h : ∀ a, IsUnit (B a)) :
    (fun a => (B a)⁻¹) ∈ zClosure blockEntries (Set.range fun n : ℕ => B ^ (n + 1)) := by
  let u : (Blocks D)ˣ := {
    val := B
    inv := fun a => (B a)⁻¹
    val_inv := funext fun a => Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (h a))
    inv_val := funext fun a => Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (h a)) }
  exact inverse_mem_zClosure_powers blockEntries block_left_polynomial u

end Holant.Residual
