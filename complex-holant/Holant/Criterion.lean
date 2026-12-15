import Holant.Lift

/-!
# Three equivalent structural criteria for a finite set of signatures

The quantifiers are uniform over all descendants. The absence of (Q)
is equivalent to a block form for every positive semidefinite gate and
to a three-pair form for every diagram supplied with its conjugate.
This part of the classification does not refer to a complexity class.
-/
open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Holant
open Classical

variable {A B I : Type} {k : Subfield ℂ} [IsAlgClosed k]
  {Γ Λ : Menu} {a : Bundle A} {b : Bundle B}

omit [IsAlgClosed k] in
theorem HasMap.physical {M : Matrix A B ℂ} (h : HasMap k Γ b a.dual Mᴴ) :
    HasMap k Γ a b.dual (M.map star) := by
  simpa only [Bundle.dual_dual] using h.conjugate

omit [IsAlgClosed k] in
theorem HasMap.physicalAdj {M : Matrix A B ℂ} (h : HasMap k Γ a.dual b M) :
    HasMap k Γ b.dual a (M.map star)ᴴ := by
  have he : (M.map star)ᴴ = Mᵀ := by ext; simp
  rw [he]
  simpa only [Bundle.dual_dual] using h.transpose

theorem NoQ.gram [Fintype A] [Fintype B] [Fintype I] (q : NoQ k Γ) (hg : Γ.over k)
    {M : Matrix (A × B) I ℂ} (h : Has k Γ (a ⊙ₕ b) (M * Mᴴ)) : BlockForm (M * Mᴴ) := by
  by_cases hm : M = 0
  · rw [hm,Matrix.zero_mul]
    exact .zero
  have ht := h.transfer
  rw [transfer_gram] at ht
  obtain ⟨p,hp,r⟩ := Extends.support hg ht.krausAdj.act_one (marginalA_psd (slices M)).isHermitian
  obtain ⟨w,hw,s⟩ := Extends.support r.over (ht.keep r).act_one (marginalB_psd (slices M)).isHermitian
  -- Both image steps must occur along one chain of lists.
  have hw' : Has k (arrow b b w :: arrow a.dual a.dual p :: Γ) b w := .named List.mem_cons_self
  obtain ⟨V,fv,nv,T,Δ',d,ht',ew,u,hT,hT'⟩ := Extends.imageFrame s.over
    hw' hw.proj (marginalB_ne hm hw)
  have hp' : Has k (arrow a.dual a.dual p :: Γ) a.dual p := .named List.mem_cons_self
  obtain ⟨U,fu,nu,E,Δ,c,he,ep,t,hE,hE'⟩ := Extends.imageFrame u.over
    (hp'.keep (s.trans u)) hp.proj (marginalA_ne hm hp)
  have e := ((r.trans s).trans u).trans t
  have hh : Has k Δ (c.dual ⊙ₕ d) (restrictGate (E.map star ⊗ₖ T) (M * Mᴴ)) :=
    Has.compress (h.keep e) (Draw.tensorMap hE'.physical (hT.keep t))
      (by rw [conjTranspose_kronecker]; exact Draw.tensorMap hE.physicalAdj (hT'.keep t))
  rw [← ep] at hp
  rw [← ew] at hw
  have hf := restrict_faithful rfl hp hw he ht'
  apply BlockForm.recover rfl hp hw he ht'
  exact (q.later e.reach).full e.over hh
    ((posSemidef_self_mul_conjTranspose _).conjTranspose_mul_mul_same _) hf.1 hf.2

theorem NoQ.positive [Fintype A] [Fintype B] (q : NoQ k Γ) (hg : Γ.over k)
    {R : Sq (A × B)} (h : Has k Γ (a ⊙ₕ b) R) (hr : R.PosSemidef) : BlockForm R := by
  have he : CFC.sqrt R * (CFC.sqrt R)ᴴ = R := by
    rw [(CFC.sqrt_nonneg R).posSemidef.isHermitian.eq,← sq,CFC.sq_sqrt _ hr.nonneg]
  exact he ▸ q.gram hg (a := a) (b := b) (M := CFC.sqrt R) (by rwa [he])

theorem NoQ.positiveBlocks (q : NoQ k Λ) : PositiveBlocks k Λ :=
  fun _ r _ _ _ _ _ _ _ h hr => (q.later r).positive r.over h hr

theorem noQ_iff_blocks : NoQ k Λ ↔ PositiveBlocks k Λ :=
  ⟨NoQ.positiveBlocks,PositiveBlocks.noQ⟩

theorem noQ_iff_threeGroups : NoQ k Λ ↔ ThreeGroups k Λ :=
  noQ_iff_blocks.trans blocks_iff_threeGroups

/-- All signatures of a set are present simultaneously, including the
different sign assignments. No unary family is supplied for free. -/
theorem structural_criterion [Finite I] [Nonempty I] (F : Finset (Signature I))
    (h : ∀ f ∈ F, ∀ i, f.value i ∈ k) :
    Reach k (Signature.initial F) (Signature.initial F) ∧
    (NoQ k (Signature.initial F) ↔ PositiveBlocks k (Signature.initial F)) ∧
    (NoQ k (Signature.initial F) ↔ ThreeGroups k (Signature.initial F)) :=
  ⟨.start (Signature.initial_over h),noQ_iff_blocks,noQ_iff_threeGroups⟩

end Holant
