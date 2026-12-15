import Holant.PrimePieces

/-!
# An identity with finitely many hidden coefficients

Keep the change of basis as hidden coordinates. Nullstellensatz expresses
a polynomial test, raised to a fixed power, in the ideal of the imposed
equations modulo the identities of the combined tuple. Expand only in
the hidden variables. Their values need not have limits.
-/

open MvPolynomial
noncomputable section
namespace Holant.Jets
open Classical

variable {I J : Type} {V : Set (J ⊕ I → ℂ)} {Q : Ideal (MvPolynomial I ℂ)}

def erase (x : J ⊕ I → ℂ) : I → ℂ := x ∘ Sum.inr

def hidden (J : Type) (Q : Ideal (MvPolynomial I ℂ)) :=
  (MvPolynomial.map (σ := J) (Ideal.Quotient.mk Q)).comp (sumAlgEquiv ℂ J I).toRingHom

theorem inr (J : Type) {p : MvPolynomial I ℂ} (h : p ∈ Q) :
    rename (Sum.inr : I → J ⊕ I) p ∈ RingHom.ker (hidden J Q) := by
  rw [RingHom.mem_ker,hidden,RingHom.comp_apply]
  have he : sumAlgEquiv ℂ J I (rename Sum.inr p) = C p := by
    clear h
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add f g hf hg => simp only [map_add,hf,hg]
    | mul_X f i hf => simp [hf]
  change MvPolynomial.map _ (sumAlgEquiv ℂ J I (rename Sum.inr p)) = 0
  rw [he,map_C,Ideal.Quotient.eq_zero_iff_mem.mpr h,map_zero]

theorem coeff_mem {p : MvPolynomial (J ⊕ I) ℂ} (hp : p ∈ RingHom.ker (hidden J Q))
    (d : J →₀ ℕ) : (sumAlgEquiv ℂ J I p).coeff d ∈ Q := by
  rw [RingHom.mem_ker,hidden,RingHom.comp_apply] at hp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [← coeff_map]
  change MvPolynomial.map _ (sumAlgEquiv ℂ J I p) = 0 at hp
  rw [hp]
  simp

theorem split_eval (p : MvPolynomial (J ⊕ I) ℂ) (z : J ⊕ I → ℂ) :
    eval z p = eval₂ (eval (erase z)) (z ∘ Sum.inl) (sumAlgEquiv ℂ J I p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add,hf,hg,map_add,eval₂_add]
  | mul_X f i hf =>
    cases i <;> simp [hf,erase]

theorem certificate [Finite I] [Finite J] (p : MvPolynomial I ℂ)
    (test : ∀ z ∈ zClosure id V, erase z ∈ zeroLocus ℂ Q → eval (erase z) p = 0) :
    ∃ (r : ℕ) (L : Type) (_ : Fintype L) (q : L → MvPolynomial I ℂ)
      (b : L → (J → ℂ) → ℂ), (∀ i, q i ∈ Q) ∧
      ∀ z ∈ V, eval (erase z) p ^ r = ∑ i, b i (z ∘ Sum.inl) * eval (erase z) (q i) := by
  let W := vanishingIdeal ℂ V
  let T := W ⊔ RingHom.ker (hidden J Q)
  have he : rename (Sum.inr : I → J ⊕ I) p ∈ T.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ) T,mem_vanishingIdeal_iff]
    intro z hz
    rw [aeval_eq_eval,eval_rename]
    apply test z
    · exact fun f hf => by
        rw [← aeval_eq_eval]
        exact mem_zeroLocus_iff.mp hz f
          (le_sup_left (a := W) (b := RingHom.ker (hidden J Q))
            (mem_vanishingIdeal_iff.mpr (by simpa only [aeval_eq_eval,id_eq] using hf)))
    · rw [mem_zeroLocus_iff]
      intro f hf
      have hh := mem_zeroLocus_iff.mp hz _ (le_sup_right (a := W) (inr J hf))
      rw [aeval_eq_eval,eval_rename] at hh
      rw [aeval_eq_eval]
      exact hh
  obtain ⟨r,hr⟩ := he
  obtain ⟨f,hf,g,hg,he⟩ := Submodule.mem_sup.mp hr
  let G := sumAlgEquiv ℂ J I g
  let L := ↥G.support
  refine ⟨r,L,inferInstance,fun i => G.coeff i.val,
    fun i w => ∏ j ∈ i.val.support, w j ^ i.val j,fun i => coeff_mem hg _,?_⟩
  intro z hz
  have hh : eval z f = 0 := by
    rw [← aeval_eq_eval]
    exact mem_vanishingIdeal_iff.mp hf z hz
  rw [show erase z = z ∘ Sum.inr from rfl,← eval_rename,← map_pow,← he,map_add,hh,zero_add,
    split_eval,eval₂_eq]
  exact (Finset.sum_attach G.support _).symm.trans (Finset.sum_congr rfl fun i _ => mul_comm _ _)

end Holant.Jets
