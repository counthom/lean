import Holant.ResidualAxis

/-!
# A simultaneous unitary frame for all the factors at one slot

Start with one nonzero diagonal product, choose one unit column in its
image, and apply all the product matrix units. Distinct tuples give
orthogonal columns. Equality of dimensions makes this frame full.
-/

namespace Holant.Residual
open Matrix Measurement Classical
noncomputable section

variable {A J : Type} {D : J → Type} [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J]
  [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
  {T : ∀ j, TraceEmbedding (D j) A}

structure TensorFrame (T : ∀ j, TraceEmbedding (D j) A) where
  cols : Matrix A (∀ j, D j) ℂ
  frame : Frame cols
  full : cols * colsᴴ = 1
  axes : ∀ i M, (T i).repr M * cols = cols * axis i M

def basisFrame (T : ∀ j, TraceEmbedding (D j) A) (s : List J) (e : ∀ j, D j)
    (w : Matrix A Unit ℂ) : Matrix A (∀ j, D j) ℂ :=
  of fun i x => (ordered T s x e * w) i ()

omit [DecidableEq A] in
theorem frame_criterion {B : Type} [hb : DecidableEq B] {U : Matrix A B ℂ}
    (h : Uᴴ * U = 1) : Frame U := by
  obtain rfl : hb = Classical.typeDecidableEq B := Subsingleton.elim _ _
  exact h

namespace CommutingFactors
variable (h : CommutingFactors T) {s : List J} (hs : s.Nodup) (hc : ∀ i, i ∈ s)
  {e : ∀ j, D j} {w : Matrix A Unit ℂ}
include h hs hc

omit [DecidableEq J] in
theorem basis_orth (hw : Frame w) (he : ordered T s e e * w = w) :
    Frame (basisFrame T s e w) := by
  apply frame_criterion
  apply Matrix.ext
  intro x y
  change ((ordered T s x e * w)ᴴ * (ordered T s y e * w)) () () = _
  rw [conjTranspose_mul, h.adjoint_word hs, Matrix.mul_assoc,
    ← Matrix.mul_assoc (ordered T s e x), Matrix.one_apply]
  by_cases hx : x = y
  · subst y
    rw [h.word_mul hs, he, hw.eq, Matrix.one_apply_eq, ite_eq_left rfl]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    rw [h.word_off hs _ _ _ _ ⟨i, hc i, hi⟩, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.zero_apply, ite_eq_right hx]

theorem basis_unit (i : J) (a b : D i) :
    factorUnits (T i) a b * basisFrame T s e w =
      basisFrame T s e w * axis i (single a b 1) := by
  ext k x
  rw [mul_axis_unit]
  change (factorUnits (T i) a b * (ordered T s x e * w)) k () = _
  rw [← Matrix.mul_assoc, h.act_word hs (hc i)]
  split
  · rfl
  · rw [Matrix.zero_mul, Matrix.zero_apply]

theorem basis_axis (i : J) (M : Sq (D i)) :
    (T i).repr M * basisFrame T s e w = basisFrame T s e w * axis i M := by
  induction M using Matrix.induction_on' with
  | h_zero => rw [map_zero, Matrix.zero_mul, axis_zero, Matrix.mul_zero]
  | h_add X Y hx hy =>
    rw [map_add, Matrix.add_mul, hx, hy, axis_add, Matrix.mul_add]
  | h_std_basis a b z =>
    have he : single a b z = z • single a b (1 : ℂ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [he, map_smul, Matrix.smul_mul, axis_smul, Matrix.mul_smul]
    exact congrArg (z • ·) (h.basis_unit hs hc i a b)

end CommutingFactors

theorem frame_full_of_card {B : Type} [Fintype B] {U : Matrix A B ℂ} (h : Frame U)
    (hc : Fintype.card A = Fintype.card B) : U * Uᴴ = 1 := by
  have hp := OrthProj.one.sub h.proj (Matrix.one_mul _)
  have he : (1 - U * Uᴴ).trace = 0 := by
    rw [trace_sub, trace_mul_comm, h.eq, Matrix.trace_one, Matrix.trace_one, hc, sub_self]
  exact (sub_eq_zero.mp (hp.psd.trace_eq_zero_iff.mp he)).symm

theorem CommutingFactors.tensor_frame [Nonempty A] [∀ j, Nonempty (D j)]
    (h : CommutingFactors T) (hd : Fintype.card A = ∏ j, Fintype.card (D j)) :
    Nonempty (TensorFrame T) := by
  let s := (Finset.univ : Finset J).toList
  have hs : s.Nodup := Finset.nodup_toList _
  have hc : ∀ i, i ∈ s := by simp [s]
  obtain ⟨e, he⟩ := h.word_seed hs
  have hp : OrthProj (ordered T s e e) := ⟨h.adjoint_word hs e e, h.word_mul hs e e e⟩
  obtain ⟨w, hw, _, _, hfix⟩ := hp.column (k := ⊤) (by intro i j; simp) he
  have hf := h.basis_orth hs hc hw hfix
  refine ⟨⟨basisFrame T s e w, hf, frame_full_of_card hf ?_, h.basis_axis hs hc⟩⟩
  rw [Fintype.card_pi, hd]

end
end Holant.Residual
