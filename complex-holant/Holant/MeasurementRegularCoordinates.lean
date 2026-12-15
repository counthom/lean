import Holant.MeasurementRegularModel

/-!
# Multiplication in classical coordinates

Use a right inverse on the range of the bilinear Gram. Choosing it so
that its product with the Gram is Hermitian makes the slice of the unit
an orthogonal projection. The coordinate left representation is faithful
even when the displayed alphabet is redundant.
-/

namespace Holant
open Matrix
noncomputable section

variable {W I : Type} [Fintype W] [Fintype I]

theorem Admits.orth_inverse {k : Subfield ℂ} [IsAlgClosed k] [ConjField k]
    {Γ : Menu} {a : Bundle I} [DecidableEq I] {G : Sq I}
    (h : Admits k Γ a a G) (hg : Γ.over k) (ha : Alphabet k Γ a) :
    ∃ J, InnerInverse G J ∧ (J * G).IsHermitian ∧ Admits k Γ a a J := by
  have ht := h.adjoint ha ha
  obtain ⟨K, hk, hc⟩ := (h.mul ht).inner_hermitian hg (isHermitian_mul_conjTranspose_self G)
  have he : InnerInverse (Gᴴᴴ * Gᴴ) K := by rwa [conjTranspose_conjTranspose]
  have hw := he.of_gram
  rw [conjTranspose_conjTranspose] at hw
  let P := Gᴴ * K * G
  have hr : P * Gᴴ = Gᴴ := by
    simpa only [InnerInverse, P, Matrix.mul_assoc] using hw
  have hs : P * Pᴴ = Pᴴ := by
    have hh : Pᴴ = Gᴴ * (Gᴴ * K)ᴴ := conjTranspose_mul _ _
    rw [hh, ← Matrix.mul_assoc, hr]
  have hp : P.IsHermitian := by
    have hu : Pᴴ.IsHermitian := hs ▸ isHermitian_mul_conjTranspose_self P
    simpa only [conjTranspose_conjTranspose] using hu.conjTranspose
  refine ⟨Gᴴ * K, ?_, hp, ht.mul hc⟩
  have hj := congrArg Matrix.conjTranspose hr
  rw [conjTranspose_mul, conjTranspose_conjTranspose, hp.eq] at hj
  rw [InnerInverse, Matrix.mul_assoc]
  exact hj

namespace Measurement.Regular
variable (F : I → Sq W) (J : Sq I)

def gram : Sq I := analysisMap F * synthesis F

def encode : Sq W →ₗ[ℂ] (I → ℂ) where
  toFun X := J *ᵥ analysisMap F *ᵥ flat X
  map_add' X Y := by rw [flat_add, mulVec_add, mulVec_add]
  map_smul' z X := by rw [flat_smul, mulVec_smul, mulVec_smul]; rfl

theorem encode_blend (v : I → ℂ) : encode F J (blend F v) = (J * gram F) *ᵥ v := by
  change J *ᵥ analysisMap F *ᵥ flat (blend F v) = _
  rw [← synthesis_apply, mulVec_mulVec, mulVec_mulVec, gram, Matrix.mul_assoc]

def left : Sq W →ₗ[ℂ] Sq I where
  toFun X := of fun i j => encode F J (X * F j) i
  map_add' X Y := by ext; simp [Matrix.add_mul]
  map_smul' z X := by ext; simp [Matrix.smul_mul]

def tensor : Matrix (I × I) I ℂ :=
  of fun x i => encode F J (F x.1 * F x.2) i

theorem left_apply (X : Sq W) (v : I → ℂ) :
    left F J X *ᵥ v = encode F J (X * blend F v) := by
  funext i
  simp only [left, LinearMap.coe_mk, AddHom.coe_mk, mulVec, dotProduct, of_apply,
    blend, Matrix.mul_sum, Matrix.mul_smul, map_sum, map_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem slice_eq (v : I → ℂ) : sliceOne (tensor F J) v = left F J (blend F v) := by
  ext i j
  change (∑ a, encode F J (F a * F j) i * v a) = encode F J (blend F v * F j) i
  simp only [blend, Matrix.sum_mul, Matrix.smul_mul, map_sum, map_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable [DecidableEq W]

theorem left_one : left F J 1 = J * gram F := by
  apply mulVec_injective
  funext v
  rw [left_apply, Matrix.one_mul, encode_blend]

variable {F J} {S : Subalgebra ℂ (Sq W)} (hs : Spans F S) (hf : TraceFaithful S)
  (hj : InnerInverse (gram F) J)
include hs hf hj

theorem blend_encode {X : Sq W} (hx : X ∈ S) : blend F (encode F J X) = X := by
  have hh := (TraceProjection.of_gram hs hf hj).fixes X hx
  apply flat_injective
  rw [← synthesis_apply]
  have he := congrArg flat hh
  rw [flat_act, ← mulVec_mulVec, ← mulVec_mulVec] at he
  exact he

theorem left_mul (X : Sq W) {Y : Sq W} (hy : Y ∈ S) :
    left F J (X * Y) = left F J X * left F J Y := by
  apply mulVec_injective
  funext v
  rw [← mulVec_mulVec, left_apply, left_apply, left_apply,
    blend_encode hs hf hj (S.mul_mem hy (hs.mix v)), Matrix.mul_assoc]

theorem at_unit {X : Sq W} (hx : X ∈ S) :
    blend F (left F J X *ᵥ encode F J 1) = X := by
  rw [left_apply, blend_encode hs hf hj S.one_mem, Matrix.mul_one,
    blend_encode hs hf hj hx]

theorem left_injective : Function.Injective ((left F J).comp S.val.toLinearMap) := by
  intro X Y h
  change left F J X.val = left F J Y.val at h
  apply Subtype.ext
  exact (at_unit hs hf hj X.property).symm.trans (by rw [h, at_unit hs hf hj Y.property])

omit hf hj in
theorem left_range : Set.range ((left F J).comp S.val.toLinearMap) = Set.range (sliceOne (tensor F J)) := by
  ext M
  constructor
  · rintro ⟨X, rfl⟩
    obtain ⟨v, hv⟩ := hs.rep X.property
    exact ⟨v, by rw [slice_eq, hv]; rfl⟩
  · rintro ⟨v, rfl⟩
    exact ⟨⟨blend F v, hs.mix v⟩, (slice_eq _ _ _).symm⟩

theorem sharp_model (hp : (J * gram F).IsHermitian) (ht : Triangle (tensor F J)) :
    ∃ d : MatrixSystem S, ∀ X : S, left F J (d.sharp X) = (left F J X.val)ᴴ := by
  refine regular_model (left_injective hs hf hj) ?_ ht (left_range hs) ?_
  · intro X Y
    exact left_mul hs hf hj X.val Y.property
  · change (left F J 1).IsHermitian
    rwa [left_one]

end Measurement.Regular
end
end Holant
