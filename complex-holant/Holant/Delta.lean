import Holant.LoopMinimum

/-!
# Uniform vanishing of the interaction invariant

The exponent works on the entire scalar closure, including all singular
limits. It is independent of the number and size of the drawings.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant
open Classical Replica Interaction Words

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {a : Bundle A} {b : Bundle B} {k : Subfield ℂ} {Γ : Menu} {M : Sq (A × B)}

theorem Factors.powers (h : Factors (A := A) (B := B) (R := ℂ) M) (n : ℕ) :
    Factors (A := A) (B := B) (R := ℂ) (M^n) := by
  obtain ⟨U,V,rfl⟩ := (kronecker_iff_minors M).mpr ((factors_iff_minorLaw _).mp h)
  have he : (U ⊗ₖ V)^n = (U^n) ⊗ₖ (V^n) := by
    induction n with
    | zero => rw [pow_zero,pow_zero,pow_zero,one_kronecker_one]
    | succ n ih => rw [pow_succ,ih,← mul_kronecker_mul,← pow_succ,← pow_succ]
  exact ⟨U^n,V^n,fun i l j t => congrArg (fun Z => Z (i,l) (j,t)) he⟩

theorem delta_unscale {z : ℂ} (hz : z ≠ 0) {n : ℕ} (h : Interaction.delta ((z • M)^n) = 0) :
    Interaction.delta (M^n) = 0 := by
  rw [smul_pow,delta_scale] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

variable [IsAlgClosed k] [ConjField k]

theorem NoQ.drawn_delta (hq : NoQ k Γ) (hg : Γ.over k)
    (h : Has k Γ (a ⊙ₕ b) M) (hu : IsUnit M)
    {z : ℂ} (hz : z ≠ 0) {H : Submonoid ℂˣ} [Monoid.FG H] [IsMulTorsionFree H]
    {m : ℕ} (hs : Bases (z • M) m H) (n : ℕ) : Interaction.delta (M^(m*n)) = 0 := by
  obtain ⟨Δ,u,v,Y,r,ht,hy,he⟩ := loop_min hg h
  have hb : Bases (z • Y) m H := by unfold Bases; rw [he.spectrum]; exact hs
  have hu' : IsUnit (z • M) := hu.smul (Units.mk0 z hz)
  have hi : IsUnit (z • Y) :=
    (spectrum.zero_notMem_iff _).mp (by rw [he.spectrum]; exact (spectrum.zero_notMem_iff _).mpr hu')
  have hf := (hq.later r).product_power r.over ht ((coneMap_of_has hy).scale z) hi hb
  rw [← he.delta]
  apply delta_unscale hz
  rw [pow_mul]
  exact Interaction.zero (hf.powers n)

theorem NoQ.uniform_delta (hq : NoQ k Γ) (hg : Γ.over k) (a : Bundle A) (b : Bundle B) :
    ∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, ∀ M : Sq (A × B),
      ConeMap k Γ (a ⊙ₕ b) (a ⊙ₕ b) M → IsUnit M → Interaction.delta (M^(m*n)) = 0 := by
  obtain ⟨K,hK,hs⟩ := Γ.arithmetic
  obtain ⟨m,hm,hb⟩ := uniform_bases K hK (A × B)
  refine ⟨m,hm,fun n M h hu => ?_⟩
  refine (poly_delta (m*n) (F := id) Words.poly_id).zero (h.invertible hu) ?_
  rintro _ ⟨c,X,⟨hx,hi⟩,rfl⟩
  obtain ⟨z,hz,ho⟩ := hx.projective_over hs
  have hi' : IsUnit (z • X) := hi.smul (Units.mk0 z hz)
  obtain ⟨H,hfg,hf,he⟩ := hb _ hi' (fun i j => ho (i,j))
  dsimp only [id_eq]
  rw [smul_pow,delta_scale,hq.drawn_delta hg hx hi hz he n,mul_zero]

end Holant
