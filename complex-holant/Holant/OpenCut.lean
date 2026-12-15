import Holant.FixedSupport

/-!
# Choosing actual diagrams on determinant open sets

The matrix at the closure point can be singular. Only the two designated
compressions must be invertible. This works even if the two tests coincide.
-/

open Matrix
noncomputable section
namespace Holant
open Classical

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem rank_decompose (X : Sq A) : ∃ J : Matrix A (Fin X.rank) ℂ,
    ∃ L : Matrix (Fin X.rank) A ℂ, X = J*L := by
  let f := X.toLin'
  let e : f.range ≃ₗ[ℂ] (Fin X.rank → ℂ) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_pi,Fintype.card_fin]; rfl)
  let g := f.range.subtype.comp e.symm.toLinearMap
  let l := e.toLinearMap.comp f.rangeRestrict
  refine ⟨LinearMap.toMatrix' g,LinearMap.toMatrix' l,?_⟩
  rw [← LinearMap.toMatrix'_comp]
  have h : g.comp l = f := by ext v i; simp [g,l]
  rw [h,LinearMap.toMatrix'_toLin']

theorem unit_of_rank {X : Sq A} (h : Fintype.card A ≤ X.rank) : IsUnit X := by
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  change Function.Surjective X.mulVecLin
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_pi]
  exact le_antisymm (rank_le_card_width X) h

namespace Replica
variable {k : Subfield ℂ} {Γ : Menu} {a : Bundle A} {P : Sq A}

omit [DecidableEq A] in
theorem det_compress (L : Matrix B A ℂ) (J : Matrix A B ℂ) :
    PolyFn entries (fun X => (L*X*J).det) :=
  PolyFn.det fun i j => Residual.compression_polynomial L J (i,j)

omit [Fintype A] [DecidableEq A] in
theorem unit_smul_cancel {Y : Sq B} {z : ℂ} (h : IsUnit (z • Y)) : IsUnit Y := by
  have hh := ((z • Y).isUnit_iff_isUnit_det.mp h).ne_zero
  rw [det_smul] at hh
  exact Y.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hh))

omit [DecidableEq A] in
theorem ConeMap.restrict [Nonempty B] (h : ConeMap k Γ a a P)
    {L R : Matrix B A ℂ} {J S : Matrix A B ℂ}
    (hu : IsUnit (L*P*J)) (hv : IsUnit (R*P*S)) :
    P ∈ Words.cone {X | Has k Γ a X ∧ IsUnit (L*X*J) ∧ IsUnit (R*X*S)} := by
  have hp := (det_compress L J).mul (det_compress R S)
  have he := hp.on_open h.matrix (mul_ne_zero
    ((L*P*J).isUnit_iff_isUnit_det.mp hu).ne_zero
    ((R*P*S).isUnit_iff_isUnit_det.mp hv).ne_zero)
  refine zClosure_mono ?_ he
  rintro _ ⟨rfl|⟨z,Y,hy,rfl⟩,hne⟩
  · simp at hne
  · rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul] at hne
    exact ⟨z,Y,⟨hy,unit_smul_cancel ((z • (L*Y*J)).isUnit_iff_isUnit_det.mpr
      (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hne))),
      unit_smul_cancel ((z • (R*Y*S)).isUnit_iff_isUnit_det.mpr
      (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hne)))⟩,rfl⟩

omit [DecidableEq A] in
theorem ConeMap.minimal [Nonempty B] {J : Matrix A B ℂ} {L : Matrix B A ℂ}
    (h : ConeMap k Γ a a (J*L)) (he : L*J = 1) :
    ∃ X, Has k Γ a X ∧ IsUnit (L*X*J) ∧
      ∀ Y, Has k Γ a Y → IsUnit (L*Y*J) → X.rank ≤ Y.rank := by
  have hu : IsUnit (L*(J*L)*J) := by
    rw [← Matrix.mul_assoc,he,Matrix.one_mul,he]; exact isUnit_one
  obtain ⟨Z,hz,hu,_⟩ := Words.cone_nonempty (h.restrict hu hu)
  let p (X : Sq A) := Has k Γ a X ∧ IsUnit (L*X*J)
  have hex : ∃ n, ∃ X, p X ∧ X.rank = n := ⟨_,Z,⟨hz,hu⟩,rfl⟩
  obtain ⟨X,hx,hmin⟩ := Nat.find_spec hex
  exact ⟨X,hx.1,hx.2,fun Y hY hu => hmin.le.trans (Nat.find_min' hex ⟨Y,⟨hY,hu⟩,rfl⟩)⟩

end Replica
end Holant
