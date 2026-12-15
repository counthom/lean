import Holant.MeasurementRefinement

/-!
# Available inverses on each unchanged block

Both labels of a pair are tested for nonzero value. In the block the gate
is the adjoint divided by a scalar read from two traces. Exchanging the labels
gives the inverse and the paired family still spans the entire corner.
-/

namespace Holant.Measurement
open Matrix
open scoped ComplexOrder
noncomputable section

variable {I D : Type*} [Fintype D]

abbrev Live (M : I → Matrix D D ℂ) := {i : I // M i ≠ 0}

def readInverse (P A : Matrix D D ℂ) : Matrix D D ℂ :=
  (P.trace / (Aᴴ * A).trace) • Aᴴ

def paired (P : Matrix D D ℂ) (M : I → Matrix D D ℂ)
    (ij : Live M × Live M) : Matrix D D ℂ :=
  readInverse P (M ij.1) * M ij.2

structure ScaledFrame (P : Matrix D D ℂ) (M : I → Matrix D D ℂ) : Prop
    extends Corner P M where
  scalar : ∀ i, ∃ c : ℂ, (M i)ᴴ * M i = c • P

namespace ScaledFrame
variable {M : I → Matrix D D ℂ} {P : Matrix D D ℂ} (h : ScaledFrame P M)
include h

theorem live (hp : P ≠ 0) : Nonempty (Live M) := by
  by_contra hn
  have he (i : I) : M i = 0 := by
    by_contra hi
    exact hn ⟨⟨i, hi⟩⟩
  have hz : Submodule.span ℂ (Set.range M) ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact he i
  exact hp (hz h.identity_mem)

theorem inv_left (i : Live M) : readInverse P (M i) * M i = P := by
  obtain ⟨c, hc⟩ := h.scalar i
  have hn : ((M i)ᴴ * M i).trace ≠ 0 :=
    fun he => i.property (trace_conjTranspose_mul_self_eq_zero_iff.mp he)
  rw [hc, trace_smul, smul_eq_mul] at hn
  rw [readInverse, Matrix.smul_mul, hc, trace_smul, smul_eq_mul, smul_smul,
    div_mul_eq_mul_div, mul_comm P.trace c, div_self hn, one_smul]

theorem inv_support (i : Live M) :
    P * readInverse P (M i) = readInverse P (M i) ∧
      readInverse P (M i) * P = readInverse P (M i) := by
  simp only [readInverse, Matrix.mul_smul, Matrix.smul_mul,
    h.toCorner.adjoint.left, h.toCorner.adjoint.right, and_self]

variable [DecidableEq D]

theorem inv_right (i : Live M) : M i * readInverse P (M i) = P := by
  let A := readInverse P (M i)
  have he : (1 - P + A) * (1 - P + M i) = 1 := by
    simp only [A, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, Matrix.one_mul, h.idem, h.left, (h.inv_support i).2, h.inv_left,
      sub_self, add_sub_cancel_right, zero_add, sub_add_cancel]
  have hh := mul_eq_one_comm.mp he
  simp only [A, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, Matrix.one_mul, h.idem, h.right, (h.inv_support i).1, sub_self,
    add_sub_cancel_right, zero_add] at hh
  exact add_left_cancel (hh.trans (sub_add_cancel (1 : Matrix D D ℂ) P).symm)

omit [DecidableEq D] in
theorem identity (i : Live M) : paired P M (i, i) = P := h.inv_left i

theorem cancel (i j k : Live M) : paired P M (i, j) * paired P M (j, k) = paired P M (i, k) := by
  change readInverse P (M i) * M j * (readInverse P (M j) * M k) = _
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (M j), h.inv_right j, h.left]
  rfl

theorem inverse (ij : Live M × Live M) : paired P M ij * paired P M ij.swap = P := by
  exact (h.cancel ij.1 ij.2 ij.1).trans (h.identity _)

omit [DecidableEq D] in
theorem pair_corner (hp : P ≠ 0) : Corner P (paired P M) where
  toProjection := h.toProjection
  left ij := by rw [paired, ← Matrix.mul_assoc, (h.inv_support ij.1).1]
  right ij := by rw [paired, Matrix.mul_assoc, h.right]
  full X := by
    obtain ⟨i⟩ := h.live hp
    let V := Submodule.span ℂ (Set.range (paired P M))
    have hspan (Y : Matrix D D ℂ) (hy : Y ∈ Submodule.span ℂ (Set.range M)) :
        readInverse P (M i) * Y ∈ V := by
      induction hy using Submodule.span_induction with
      | mem _ he =>
        obtain ⟨j, rfl⟩ := he
        by_cases hj : M j = 0
        · rw [hj, Matrix.mul_zero]
          exact V.zero_mem
        · exact Submodule.subset_span ⟨(i, ⟨j, hj⟩), rfl⟩
      | zero => rw [Matrix.mul_zero]; exact V.zero_mem
      | add x y _ _ hx hy => rw [Matrix.mul_add]; exact V.add_mem hx hy
      | smul a x _ hx => rw [Matrix.mul_smul]; exact V.smul_mem _ hx
    have hh := hspan _ (h.full (M i * X))
    rw [← Matrix.mul_assoc P, h.left, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.inv_left] at hh
    exact hh

end ScaledFrame

/-- All conclusions on the one-copy factors preceding the finite-group step. -/
theorem one_copy_pairs [Fintype I] [DecidableEq D] {M : I → Matrix D D ℂ}
    (hs : Submodule.span ℂ (Set.range M) = ⊤)
    (ht : Tested M 1 (Fintype.card D)) :
    let B := level M 1 (Fintype.card D)
    Blocks B 1 ∧ ∀ s, B s ≠ 0 →
      let N := restrictTo (B s) M
      Nonempty (Live N) ∧ Corner (B s) (paired (B s) N) ∧
      (∀ i, paired (B s) N (i, i) = B s) ∧
      ∀ ij, paired (B s) N ij * paired (B s) N ij.swap = B s := by
  obtain ⟨hb, hc⟩ := one_copy_refinement hs ht
  refine ⟨hb, fun s hp => ?_⟩
  have h : ScaledFrame _ _ := ⟨(hb.projection s).corner hs, hc s⟩
  exact ⟨h.live hp, h.pair_corner hp, h.identity, h.inverse⟩

end
end Holant.Measurement
