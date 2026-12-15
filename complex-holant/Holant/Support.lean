import Holant.Full

/-!
# Marginal supports and simultaneous compression

A positive gate can be compressed at both ends using only its two
marginals. The frame on the first wire is conjugated, consistently
with the convention for the transfer operator.
-/

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Holant
open Classical

variable {A B I U V : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype U] [Fintype V]

theorem SupportProjection.proj {P p : Sq A} (h : SupportProjection P p) :
    OrthProj p := ⟨h.hermitian,h.idem⟩

theorem SupportProjection.faithful [DecidableEq U] {P p : Sq A} (h : SupportProjection P p)
    (hp : P.PosSemidef) {E : Matrix A U ℂ} (he : Frame E) (hr : E * Eᴴ = p) :
    (restrictGate E P).PosDef := by
  obtain ⟨T,ht⟩ := h.factors
  have hw : restrictGate E P * restrictGate E T = 1 := by
    have hu : P * p = P := by
      simpa only [conjTranspose_mul,hp.isHermitian.eq,h.hermitian.eq] using
        congrArg Matrix.conjTranspose h.fixes
    unfold restrictGate
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ E Eᴴ,hr,
      Matrix.mul_assoc Eᴴ,hu,Matrix.mul_assoc Eᴴ,ht,← hr,he.right,he.eq]
  exact (hp.conjTranspose_mul_mul_same E).posDef_iff_isUnit.mpr
    (isUnit_of_mul_isUnit_left (hw.symm ▸ isUnit_one))

variable {F : I → Matrix B A ℂ} {p : Sq A} {q : Sq B} [DecidableEq A] [DecidableEq B]

omit [Fintype A] [DecidableEq A] in
theorem marginalA_sum (F : I → Matrix B A ℂ) : marginalA F = ∑ i, (F i)ᴴ * F i := by
  simp only [marginalA,kraus_adj,act_kraus,adjFamily,Matrix.mul_one,conjTranspose_conjTranspose]

omit [Fintype B] [DecidableEq B] in
theorem marginalB_sum (F : I → Matrix B A ℂ) : marginalB F = ∑ i, F i * (F i)ᴴ := by
  simp only [marginalB,act_kraus,Matrix.mul_one]

theorem marginal_left (hq : q * marginalB F = marginalB F) (i : I) : q * F i = F i := by
  let R := 1 - q
  have hz : R * marginalB F = 0 := by
    rw [show R = 1 - q from rfl,Matrix.sub_mul,Matrix.one_mul,hq,sub_self]
  have hs : ∑ i, ((R * F i) * (R * F i)ᴴ).trace = 0 := by
    calc _ = (R * marginalB F * Rᴴ).trace := by
                simp only [marginalB_sum,Matrix.mul_sum,Matrix.sum_mul,trace_sum,
                  conjTranspose_mul,Matrix.mul_assoc]
         _ = _ := by rw [hz,Matrix.zero_mul,trace_zero]
  have ht := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => (posSemidef_self_mul_conjTranspose (R * F j)).trace_nonneg)).mp hs i
      (Finset.mem_univ _)
  have he := trace_mul_conjTranspose_self_eq_zero_iff.mp ht
  change (1 - q) * F i = 0 at he
  rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at he
  exact he.symm

theorem marginal_right (hp : p * marginalA F = marginalA F) (hh : p.IsHermitian) (i : I) :
    F i * p = F i := by
  have he : marginalB (adjFamily F) = marginalA F := by rw [marginalB,marginalA,kraus_adj]
  have hx := marginal_left (F := adjFamily F) (q := p) (by rwa [he]) i
  simpa only [adjFamily,conjTranspose_mul,hh.eq,conjTranspose_conjTranspose] using
    congrArg Matrix.conjTranspose hx

omit [DecidableEq A] [DecidableEq B] [Fintype I] [Fintype A] [Fintype B] in
theorem slices_kron (E : Matrix A U ℂ) (T : Matrix B V ℂ) (M : Matrix (U × V) I ℂ)
    (i : I) : slices ((E ⊗ₖ T) * M) i = T * slices M i * Eᵀ := by
  ext b a
  simp only [slices,of_apply,mul_apply,Fintype.sum_prod_type,kroneckerMap_apply,
    transpose_apply,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq A] [DecidableEq B] [Fintype I] [Fintype U] [Fintype V] in
theorem slices_cut (E : Matrix A U ℂ) (T : Matrix B V ℂ) (M : Matrix (A × B) I ℂ)
    (i : I) : slices ((E.map star ⊗ₖ T)ᴴ * M) i = Tᴴ * slices M i * E := by
  rw [conjTranspose_kronecker,slices_kron]
  rw [show (E.map star)ᴴᵀ = E by ext; simp]

omit [DecidableEq A] [DecidableEq B] [Fintype I] [Fintype A] [Fintype B] in
theorem slices_push (E : Matrix A U ℂ) (T : Matrix B V ℂ) (M : Matrix (U × V) I ℂ)
    (i : I) : slices ((E.map star ⊗ₖ T) * M) i = T * slices M i * Eᴴ := by
  rw [slices_kron]
  rfl

variable {E : Matrix A U ℂ} {T : Matrix B V ℂ} {M : Matrix (A × B) I ℂ}

theorem slices_recover
    (hp : SupportProjection (marginalA (slices M)) (E * Eᴴ))
    (hq : SupportProjection (marginalB (slices M)) (T * Tᴴ)) :
    (E.map star ⊗ₖ T) * ((E.map star ⊗ₖ T)ᴴ * M) = M := by
  ext ⟨a,b⟩ i
  change slices ((E.map star ⊗ₖ T) * ((E.map star ⊗ₖ T)ᴴ * M)) i b a = slices M i b a
  rw [slices_push,slices_cut,← Matrix.mul_assoc,← Matrix.mul_assoc,
    marginal_left hq.fixes,Matrix.mul_assoc,marginal_right hp.fixes hp.hermitian]

variable [DecidableEq U] [DecidableEq V]

omit [Fintype U] [DecidableEq U] in
theorem cut_marginalA
    (hq : SupportProjection (marginalB (slices M)) (T * Tᴴ)) :
    marginalA (slices ((E.map star ⊗ₖ T)ᴴ * M)) = restrictGate E (marginalA (slices M)) := by
  rw [marginalA_sum,restrictGate,marginalA_sum,Matrix.mul_sum,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [slices_cut,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc T Tᴴ,← Matrix.mul_assoc (T * Tᴴ),marginal_left hq.fixes]

omit [Fintype V] [DecidableEq V] in
theorem cut_marginalB
    (hp : SupportProjection (marginalA (slices M)) (E * Eᴴ)) :
    marginalB (slices ((E.map star ⊗ₖ T)ᴴ * M)) = restrictGate T (marginalB (slices M)) := by
  rw [marginalB_sum,restrictGate,marginalB_sum,Matrix.mul_sum,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [slices_cut,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
  simp only [← Matrix.mul_assoc,Matrix.mul_assoc _ E Eᴴ,
    Matrix.mul_assoc Tᴴ (slices M i) (E * Eᴴ),marginal_right hp.fixes hp.hermitian]

end Holant
