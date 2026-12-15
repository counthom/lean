import Holant.MeasurementPairOperations

/-!
# Supported measurements in the coefficient field

A matched space is the image of an idempotent. No Hermitian basis is
required for the image rule. Choose a basis of the range over the actual
coefficient field and transport both coordinate maps to the complex
numbers. Only these two maps are added to the menu.
-/

namespace Holant.Measurement
open Matrix
noncomputable section

variable {D : Type} {k : Subfield ℂ} {Γ : Menu}
  {b : Bundle D}

variable [Fintype D] [DecidableEq D]

theorem split_over_field {K : Type} [Field K] {P : Matrix D D K}
    (h : IsIdempotentElem P) :
    ∃ (E : Matrix D (Fin P.rank) K) (R : Matrix (Fin P.rank) D K),
      E * R = P ∧ R * E = 1 := by
  let f := Matrix.toLin' P
  let e : f.range ≃ₗ[K] Fin P.rank → K := (Module.finBasis K f.range).equivFun
  let j := f.range.subtype.comp e.symm.toLinearMap
  let r := e.toLinearMap.comp f.rangeRestrict
  have hp := LinearMap.IsIdempotentElem.isProj_range f (h.map Matrix.toLinAlgEquiv')
  have hj : j.comp r = f := by
    apply LinearMap.ext
    intro x
    change (e.symm (e (f.rangeRestrict x))).val = f x
    rw [e.symm_apply_apply]
    rfl
  have hr : r.comp j = LinearMap.id := by
    apply LinearMap.ext
    intro x
    have hg : f.rangeRestrict (e.symm x).val = e.symm x :=
      Subtype.ext (hp.map_id _ (e.symm x).property)
    change e (f.rangeRestrict (e.symm x).val) = x
    rw [hg, e.apply_symm_apply]
  refine ⟨LinearMap.toMatrix' j, LinearMap.toMatrix' r, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp, hj, LinearMap.toMatrix'_toLin']
  · rw [← LinearMap.toMatrix'_comp, hr, LinearMap.toMatrix'_id]

theorem split_over_subfield {P : Sq D} (h : IsIdempotentElem P) (ho : Over k P) (hn : P ≠ 0) :
    ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Nonempty A)
      (E : Matrix D A ℂ) (R : Matrix A D ℂ),
      Over k E ∧ Over k R ∧ E * R = P ∧ R * E = 1 := by
  let Q : Matrix D D k := of fun i j => ⟨P i j, ho i j⟩
  have he : Q.map k.subtype = P := rfl
  have hi : IsIdempotentElem Q := by
    apply Matrix.map_injective (f := k.subtype) Subtype.val_injective
    change (Q * Q).map k.subtype = Q.map k.subtype
    rw [Matrix.map_mul, he, h.eq]
  obtain ⟨E, R, hp, hr⟩ := split_over_field hi
  have hp' : E.map k.subtype * R.map k.subtype = P := by rw [← Matrix.map_mul, hp, he]
  have ha : Nonempty (Fin Q.rank) := by
    by_contra! hz
    apply hn
    rw [← hp']
    ext i j
    simp [mul_apply]
  refine ⟨Fin Q.rank, inferInstance, inferInstance, ha, E.map k.subtype, R.map k.subtype,
    fun i j => (E i j).property, fun i j => (R i j).property, hp', ?_⟩
  rw [← Matrix.map_mul, hr, Matrix.map_one _ (map_zero k.subtype) (map_one k.subtype)]

theorem supported_image {P : Sq D} (hg : Γ.over k) (hp : Has k Γ b P)
    (hi : IsIdempotentElem P) (hn : P ≠ 0) :
    ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Nonempty A)
      (E : Matrix D A ℂ) (R : Matrix A D ℂ) (Δ : Menu) (a : Bundle A),
      E * R = P ∧ R * E = 1 ∧ Extends k Γ Δ ∧ HasMap k Δ b a E ∧ HasMap k Δ a b R := by
  obtain ⟨A, f, d, hu, E, R, he, hr, hs, ht⟩ :=
    split_over_subfield hi (hp.over hg) hn
  obtain ⟨Δ, u, t, e, r⟩ := Extends.image (a := b) hg he hr ht (by rwa [hs])
  exact ⟨A, f, d, hu, E, R, Δ, u, hs, ht, t, e, r⟩

end
end Holant.Measurement
