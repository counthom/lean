import Holant.TraceFormula

/-!
# Central sectors of a physical family

Reordering the trace projection and taking its stable image gives the
equality of simple summands, even for nonorthogonal decompositions.
We then adjoin all controls and pins jointly with the old names.
-/

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Holant
open Classical Measurement

variable {A I : Type} [Fintype A] [DecidableEq A] {S : Subalgebra ℂ (Sq A)}
  {k : Subfield ℂ} {Γ : Menu} {a : Bundle A}

theorem Residual.StableProjector.unique {M P Q : Sq A}
    (h : Residual.StableProjector M P) (g : Residual.StableProjector M Q) : P = Q := by
  obtain ⟨n,hs⟩ := h.stable
  obtain ⟨m,gs⟩ := g.stable
  obtain ⟨hp,X,_,hx⟩ := hs (n+m) (by omega)
  obtain ⟨hq,Y,hy,_⟩ := gs (n+m) (by omega)
  have he : P * Q = Q := by rw [hy,← Matrix.mul_assoc,hp]
  have hf : P * Q = P := by
    conv_lhs => arg 1; rw [hx]
    rw [Matrix.mul_assoc,← (g.comm.pow_right _).eq,hq,← hx]
  exact hf.symm.trans he

theorem Admits.stable {M P : Sq A} (h : Admits k Γ a a M)
    (e : Residual.StableProjector M P) : Admits k Γ a a P := by
  intro Δ r
  obtain ⟨_,s,d⟩ := h r
  obtain ⟨Q,hq,t⟩ := s.reach.stableImage (a := a) d
  rw [e.unique hq]
  exact ⟨_,⟨t,List.Subset.trans s.keep (List.subset_cons_of_subset _ (List.Subset.refl _))⟩,
    Has.named List.mem_cons_self⟩

omit [Fintype A] [DecidableEq A] in
theorem Admits.realign {P : Sq (A × A)} (h : Admits k Γ (ends a) (ends a) P) :
    Admits k Γ (a ⊙ₕ a) (a ⊙ₕ a) (realigned P) := by
  intro Δ r
  obtain ⟨_,s,d⟩ := h r
  exact ⟨_,s,Has.realign d⟩

namespace MatrixSystem

variable (d : MatrixSystem S)

theorem exchange_pair (f : d.X → ℂ) (x i j) :
    d.exchange f * (d.E x j i ⊗ₖ d.E x i j) = f x • (d.E x i i ⊗ₖ d.E x j j) := by
  rw [exchange,Matrix.sum_mul,Fintype.sum_eq_single x]
  · rw [Matrix.sum_mul,Fintype.sum_eq_single i]
    · rw [Matrix.sum_mul,Fintype.sum_eq_single j]
      · rw [Matrix.smul_mul,← mul_kronecker_mul,d.mul,d.mul]
      · intro l hl
        rw [Matrix.smul_mul,← mul_kronecker_mul,d.mul_other _ _ _ _ _ hl,
          zero_kronecker,smul_zero]
    · intro r hr
      rw [Matrix.sum_mul]
      exact Finset.sum_eq_zero fun l _ => by
        rw [Matrix.smul_mul,← mul_kronecker_mul,d.mul_other _ l _ _ _ hr,kronecker_zero,smul_zero]
  · intro y hy
    simp only [Matrix.sum_mul,Matrix.smul_mul,← mul_kronecker_mul]
    exact Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun l _ => by
      rw [d.off _ _ _ _ _ _ hy,zero_kronecker,smul_zero]

theorem exchange_mul (f g : d.X → ℂ) (h : ∀ x, g x * f x = 1) :
    d.exchange f * d.exchange g = agreement d.central := by
  conv_lhs => arg 2; unfold exchange
  simp only [Matrix.mul_sum,Matrix.mul_smul,d.exchange_pair,smul_smul,h,one_smul]
  simp only [agreement,d.central_eq,sum_kron,kron_sum]

theorem agreement_fixes (f : d.X → ℂ) :
    agreement d.central * d.exchange f = d.exchange f := by
  have he (x i j) : agreement d.central * (d.E x i j ⊗ₖ d.E x j i) =
      d.E x i j ⊗ₖ d.E x j i :=
    under_trans (d.sectors.agreement_mul x)
      (by simp only [← mul_kronecker_mul,sectors,d.central_left])
  simp only [exchange,Matrix.mul_sum,Matrix.mul_smul,he]

theorem proj_support :
    Residual.StableProjector (realigned d.proj) (agreement d.central) := by
  let f := fun x => (d.multiplicity x)⁻¹
  have he := d.exchange_mul f d.multiplicity fun x => mul_inv_cancel₀ (d.mult_ne x)
  have hf := d.exchange_mul d.multiplicity f fun x => inv_mul_cancel₀ (d.mult_ne x)
  have hc : Commute (d.exchange f) (d.exchange d.multiplicity) := he.trans hf.symm
  have hi : IsIdempotentElem (d.exchange f * d.exchange d.multiplicity) := by
    unfold IsIdempotentElem
    conv_lhs => arg 1; rw [he]
    rw [← Matrix.mul_assoc,d.agreement_fixes]
  rw [realigned_eq,← he]
  exact (Residual.stable_of_multiple hc hi (n := 1) (by rw [pow_one,he,d.agreement_fixes])).1

theorem controls [IsAlgClosed k] (hg : Γ.over k) {P : Sq (A × A)}
    (hp : TraceProjection S P) (h : Admits k Γ (ends a) (ends a) P) :
    ∃ (Δ : Menu) (n : ℕ) (_ : Nonempty d.X), Extends k Γ Δ ∧
      Has k Δ (a ⊙ₕ a) (agreement d.central) ∧ Labels k Δ n a d.central := by
  have : Nonempty A := a.nonempty
  have : Nonempty d.X := d.nonempty
  rw [d.projection_eq hp] at h
  obtain ⟨Δ,r,e⟩ := (h.realign.stable d.proj_support).realize hg
  obtain ⟨Λ,n,s,f⟩ := Extends.labels d.sectors r.over (d.sectors.over (e.over r.over)) e
  exact ⟨Λ,n,inferInstance,r.trans s,e.keep s,f⟩

end MatrixSystem

theorem Measurement.Exposed.central [Fintype I] [IsAlgClosed k] [ConjField k]
    {i : Bundle I} {F : I → Sq A} (h : Exposed k Γ i a F)
    (hg : Γ.over k) (hi : Alphabet k Γ i) (hq : NoQ k Γ) (hn : Normalized F)
    (e : Separates (Algebra.adjoin ℂ (Set.range F)) {T | Has k Γ a T}) :
    let S := Algebra.adjoin ℂ (Set.range F)
    ∃ (Δ : Menu) (d : MatrixSystem S) (n : ℕ) (_ : Nonempty d.X), Extends k Γ Δ ∧
      Has k Δ (ends a) d.proj ∧ Has k Δ (a ⊙ₕ a) (agreement d.central) ∧
      Labels k Δ n a d.central := by
  obtain ⟨_,hf,Δ,P,r,hp,g⟩ := h.semisimple hg hi hq hn e
  obtain ⟨d⟩ := hf.system
  obtain ⟨Λ,n,u,s,m,w⟩ := d.controls r.over hp g.admits
  rw [d.projection_eq hp] at g
  exact ⟨_,d,n,u,r.trans s,g.keep s,m,w⟩
end Holant
