import Holant.SectorColumns

/-!
# An encoded classical alphabet for all nonzero pieces

The change of sign uses transposition of a Hermitian projection. It is
obtained by reversing two physical coordinates and the old classical tag.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Replica
open Classical Jets

structure LabelCode {D B : Type} [Fintype D] [Fintype B] [DecidableEq B]
    (k : Subfield ℂ) (Γ : Menu) (d : Bundle D)
    (J : Matrix D B ℂ) (L : Matrix B D ℂ) : Prop where
  retract : L*J = 1
  proj : ConeMap k Γ d d (J*L)
  copy : ConeMap k Γ d (d ⊙ₕ d) (Pattern.change J L (Pattern.tensor (Multiplication.copy B ℂ)))
  cup : ConeMap k Γ d d.dual (Pattern.cupChange J 1)
  flip : ConeMap k Γ d.dual d (J.map star * L)

namespace SectorColumns

variable {A B Z : Type} {a : Bundle A} {b : Bundle B} {z : Bundle Z}
  {Γ : Menu} {k : Subfield ℂ} [Fintype Z] [DecidableEq Z]
  {I : Z → Type} [∀ t, Fintype (I t)]
  (P : ∀ t, I t → Sq A)
  (e : CopyCone k Γ z)
  (u : SliceMap k Γ z (a ⊙ₕ a) (a ⊙ₕ a) (fun t => agreement (P t)))

include e u in
theorem cup_cone [∀ t, DecidableEq (I t)] :
    ConeMap k Γ (z ⊙ₕ ends a) (z ⊙ₕ ends a).dual (Pattern.cupChange (J P) 1) := by
  unfold SliceMap at u
  rw [Bundle.dual_pair] at u
  unfold ConeMap
  rw [Bundle.dual_dual,Pattern.cupChange,Matrix.mul_one]
  exact (u.interchange.copyOut e true).same fun p => (cup P p.1 p.2).symm

variable [Fintype A] (h : ∀ t, Pieces (P t))

include h in
omit [Fintype Z] [∀ t, Fintype (I t)] in
theorem conjugate (t : Z) (i j : A) (q : Σ t, I t) :
    star (J P (t,i,j) q) = J P (t,j,i) q :=
  congrFun (congrFun (hermitian P h t q).eq j) i

include e u h in
theorem gram_cone : ConeMap k Γ (z ⊙ₕ ends a) (z ⊙ₕ ends a) (J P * (J P)ᴴ) := by
  unfold SliceMap at u
  rw [Bundle.dual_pair] at u
  have g := (u.interchange.perm (.prod (.refl _) (.comm _ _))).copyOut e false
  unfold ConeMap ends
  rw [Bundle.dual_pair,Bundle.dual_pair,Bundle.dual_dual]
  apply g.same
  rintro ⟨x,t,i,j⟩
  refine (cup P x (t,j,i)).symm.trans ?_
  simp only [mul_apply,transpose_apply,conjTranspose_apply,conjugate P h]

include h e in
theorem flip_cone {L : Matrix (Σ t, I t) B ℂ}
    (p : ConeMap k Γ (z ⊙ₕ ends a) b (J P * L)) :
    ConeMap k Γ (z ⊙ₕ ends a).dual b ((J P).map star * L) := by
  unfold ConeMap ends at *
  rw [Bundle.dual_pair,Bundle.dual_pair,Bundle.dual_dual]
  have g : InCone k Γ (z.dual ⊙ₕ z.dual) (fun p => delta p.1 p.2) := e.two false false
  have w := (g.join (i := z) (p.perm (.assoc _ _ _))).perm (.symm (.assoc _ _ _))
  apply (w.perm (.prod (.prod (.refl _) (.comm _ _)) (.refl _))).same
  rintro ⟨⟨t,i,j⟩,s⟩
  change (∑ r, delta t r * (J P * L) (r,j,i) s) = _
  simp [delta,mul_apply]
  exact Finset.sum_congr rfl fun q _ => congrArg (· * L q s) (conjugate P h t i j q).symm

variable [DecidableEq A] [∀ t, DecidableEq (I t)]

include e u h in
theorem encoded :
    ∃ L, LabelCode k Γ (z ⊙ₕ ends a) (J P) L := by
  let L := ((J P)ᴴ * J P)⁻¹ * (J P)ᴴ
  have g : L * J P = 1 := by
    rw [show L = _ from rfl,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp
      (unit P h))]
  have v : ConeMap k Γ (z ⊙ₕ ends a) (z ⊙ₕ ends a) (J P * L) := by
    unfold L
    rw [← Matrix.mul_assoc]
    exact (gram_cone P e u h).power (.project (unit P h))
  exact ⟨L,g,v,v.copy_of_columns e (product P h),cup_cone P e u,flip_cone P e h v⟩

end SectorColumns
end Holant.Replica
