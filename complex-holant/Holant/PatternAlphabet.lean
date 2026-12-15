import Holant.PatternCone
import Holant.MakeCopies
import Holant.Oblique

/-!
# An exact alphabet in the image of a projection

The unit is unnecessary. The trace of two multiplication matrices gives
the standard cap. An arbitrary nondegenerate cup then suffices to realize
the standard cup and every orientation of the copy tensor.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Replica
open Jets

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {a : Bundle A} {b : Bundle B} {k : Subfield ℂ} {Γ : Menu}
  {J : Matrix A B ℂ} {L : Matrix B A ℂ} {C : Sq B}

theorem copy_of_multiplication
    (hm : ConeMap k Γ b (b ⊙ₕ b) (Pattern.tensor (Multiplication.copy B ℂ)))
    (hc : ConeMap k Γ b b.dual C) (hu : IsUnit C) : CopyCone k Γ b := by
  have cap := hm.gram
  rw [Multiplication.gram_copy] at cap
  have hc' := hc.mul cap
  rw [Matrix.mul_one] at hc'
  have cup := (hc'.inverse hu).mul hc
  rw [Matrix.nonsing_inv_mul _ (C.isUnit_iff_isUnit_det.mp hu)] at cup
  have wire := cup.mul cap
  rw [Matrix.mul_one] at wire
  have out (r : Bool) : ConeMap k Γ (b.side r) b 1 := by cases r; exact cap; exact wire
  have input (s : Bool) : ConeMap k Γ b (b.side s).dual 1 := by
    cases s
    · rw [Bundle.side_f,Bundle.dual_dual]; exact wire
    exact cup
  intro r s t
  have h := ((out r).mul hm).mul ((input s).kron (input t))
  rw [one_kronecker_one,Matrix.one_mul,Matrix.mul_one] at h
  unfold ConeMap at h
  rw [Bundle.dual_pair,Bundle.dual_dual,Bundle.dual_dual] at h
  apply h.same
  rintro ⟨i,j,m⟩
  by_cases e : i = m <;> simp [Pattern.tensor,Multiplication.copy,trip,diagonal_apply,e]

omit [DecidableEq A] in
theorem copy_of_frame (e : L*J = 1) (hj : ConeMap k Γ a b J) (hl : ConeMap k Γ b a L)
    (hm : ConeMap k Γ a (a ⊙ₕ a)
      (Pattern.change J L (Pattern.tensor (Multiplication.copy B ℂ))))
    (hc : ConeMap k Γ a a.dual (Pattern.cupChange J C)) (hu : IsUnit C) :
    CopyCone k Γ b := by
  apply copy_of_multiplication (C := C) _ _ hu
  · rw [← Pattern.change_cancel e (Pattern.tensor (Multiplication.copy B ℂ))]
    exact (hl.mul hm).mul (hj.kron hj)
  rw [← Pattern.cup_cancel e C]
  exact (hl.mul hc).mul hl.transpose

theorem encoded_alphabet [Nonempty B] [IsAlgClosed k] [ConjField k]
    (hq : NoQ k Γ) (hg : Γ.over k) (e : L*J = 1) (hj : Over k J) (hl : Over k L)
    (hp : ConeMap k Γ a a (J*L))
    (hm : ConeMap k Γ a (a ⊙ₕ a)
      (Pattern.change J L (Pattern.tensor (Multiplication.copy B ℂ))))
    (hc : ConeMap k Γ a a.dual (Pattern.cupChange J C)) (hu : IsUnit C) :
    ∃ (Δ : Menu) (b : Bundle B), Extends k Γ Δ ∧ Alphabet k Δ b ∧
      ConeMap k Δ a b J ∧ ConeMap k Δ b a L := by
  obtain ⟨Ω,b,_,_,f,_,_,_,_,ju,lv,_⟩ := hp.oblique e hg hj hl
  have ht := copy_of_frame e ju lv (hm.keep f) (hc.keep f) hu
  obtain ⟨Δ,g,ha⟩ := ht.alphabet (hq.later f.reach) f.over
  exact ⟨Δ,b,f.trans g,ha,ju.keep g,lv.keep g⟩

end Holant.Replica
