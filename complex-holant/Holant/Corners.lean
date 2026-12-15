import Holant.Minimal
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Minimality in the full algebra

Conjugation by P leaves the traceless part of every diagonal corner
invariant. If it is nonzero it has an eigenvector. The two Gram matrices
of that eigenvector lie in the commuting corner, forcing it to commute
with P as well. This contradicts zero trace.
-/

open Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Holant
open Classical

variable {A B I : Type} [Fintype A] [Fintype B]
  {F : I → Matrix B A ℂ} {X P p q : Sq A} {Q : Sq B}

theorem cdiv_pos {x y : ℂ} (hx : 0 < x) (hy : 0 < y) : 0 < x / y := by
  obtain ⟨hx',hxi⟩ := Complex.pos_iff.mp hx
  obtain ⟨hy',hyi⟩ := Complex.pos_iff.mp hy
  rw [Complex.pos_iff, Complex.div_re, Complex.div_im, ← hxi, ← hyi]
  simpa using div_pos (mul_pos hx' hy') (Complex.normSq_pos.mpr hy.ne')

theorem energy_strict {T : Matrix B A ℂ} (hp : P.PosDef) (hq : Q.PosDef) (h : T ≠ 0) :
    0 < energy P Q T :=
  lt_of_le_of_ne (energy_nonneg hp.posSemidef hq.posSemidef T)
    fun e => h ((energy_eq_zero hp hq).mp e.symm)

theorem weight_identity [DecidableEq A] {c : ℂ} (he : P * X = c • (X * P)) :
    energy P 1 Xᴴ = c * energy 1 P Xᴴ := by
  unfold energy
  rw [conjTranspose_conjTranspose, Matrix.mul_one, Matrix.mul_assoc, he, Matrix.mul_smul,
    ← Matrix.mul_assoc, trace_smul, Matrix.mul_one, smul_eq_mul]

theorem weight_pos (hp : P.PosDef) {c : ℂ} (hx : X ≠ 0)
    (he : P * X = c • (X * P)) : 0 < c := by
  have hn : Xᴴ ≠ 0 := by simpa
  have ha := energy_strict hp PosDef.one hn
  have hb := energy_strict PosDef.one hp hn
  rw [(eq_div_iff hb.ne').mpr (weight_identity he).symm]
  exact cdiv_pos ha hb

theorem conj_of_pos {c : ℂ} (hc : 0 < c) : star c = c :=
  Complex.conj_eq_iff_im.mpr (Complex.pos_iff.mp hc).2.symm

theorem gram_comm (hp : P.PosDef) {c : ℂ} (hx : X ≠ 0)
    (he : P * X = c • (X * P)) :
    P * (X * Xᴴ) = (X * Xᴴ) * P ∧ P * (Xᴴ * X) = (Xᴴ * X) * P := by
  have hc := weight_pos hp hx he
  have ha : Xᴴ * P = c • (P * Xᴴ) := by
    simpa only [conjTranspose_mul, hp.isHermitian.eq, conjTranspose_smul, conj_of_pos hc]
      using congrArg Matrix.conjTranspose he
  constructor
  · rw [← Matrix.mul_assoc, he, Matrix.smul_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, ha, Matrix.mul_smul]
  · apply smul_right_injective (Sq A) hc.ne'
    change c • (P * (Xᴴ * X)) = c • (Xᴴ * X * P)
    rw [← Matrix.mul_assoc, ← Matrix.smul_mul, ← ha, Matrix.mul_assoc, he,
      Matrix.mul_smul, Matrix.mul_assoc]

/-- The subspace where a hypothetical nonscalar element could live. -/
def tracelessCorner (F : I → Matrix B A ℂ) (p : Sq A) : Submodule ℂ (Sq A) where
  carrier := {Z | Linked F Z ∧ p * Z = Z ∧ Z * p = Z ∧ Z.trace = 0}
  zero_mem' := ⟨.zero, by simp⟩
  add_mem' := by
    rintro X Y ⟨hx,ex,fx,tx⟩ ⟨hy,ey,fy,ty⟩
    exact ⟨hx.add hy, by simp [Matrix.mul_add, Matrix.add_mul, ex, fx, ey, fy, tx, ty]⟩
  smul_mem' := by
    rintro c X ⟨hx,ex,fx,tx⟩
    exact ⟨hx.smul c, by simp [ex,fx,tx]⟩

namespace Atom
variable (a : Atom F P p)
include a

theorem no_eigen (hp : P.PosDef) (hm : X ∈ tracelessCorner F p)
    {c : ℂ} (he : P * X = c • (X * P)) : X = 0 := by
  by_contra hn
  obtain ⟨h,hl,hr,ht⟩ := hm
  obtain ⟨h1,h2⟩ := gram_comm hp hn he
  have hr' : Xᴴ * p = Xᴴ := by
    simpa only [conjTranspose_mul, a.proj.herm.eq] using congrArg Matrix.conjTranspose hl
  have hl' : p * Xᴴ = Xᴴ := by
    simpa only [conjTranspose_mul, a.proj.herm.eq] using congrArg Matrix.conjTranspose hr
  obtain ⟨u,hu⟩ := a.scalar_commuting hp.isHermitian (h.mul h.adj) h1
    (by rw [← Matrix.mul_assoc, hl]) (by rw [Matrix.mul_assoc, hr'])
  obtain ⟨v,hv⟩ := a.scalar_commuting hp.isHermitian (h.adj.mul h) h2
    (by rw [← Matrix.mul_assoc, hl']) (by rw [Matrix.mul_assoc, hr])
  have hg : X * Xᴴ = Xᴴ * X := by
    have e := trace_mul_comm X Xᴴ
    rw [hu,hv,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul] at e
    rw [hu,hv,mul_right_cancel₀ (a.proj.tr_ne a.ne) e]
  have hw : energy P 1 Xᴴ = energy 1 P Xᴴ := by
    simp only [energy, conjTranspose_conjTranspose, Matrix.mul_one]
    rw [trace_mul_cycle, hg]
  have hb := energy_strict PosDef.one hp (show Xᴴ ≠ 0 by simpa)
  have hc : c = 1 := mul_right_cancel₀ hb.ne' ((weight_identity he).symm.trans
    (hw.trans (one_mul _).symm))
  rw [hc, one_smul] at he
  obtain ⟨w,hw'⟩ := a.scalar_commuting hp.isHermitian h he hl hr
  rw [hw', trace_smul, smul_eq_mul] at ht
  exact hn (hw'.trans (by rw [(mul_eq_zero.mp ht).resolve_right (a.proj.tr_ne a.ne), zero_smul]))

variable [Fintype I] (h : Balanced F P Q)
include h

theorem stable [DecidableEq A] (Z : Sq A) (hz : Z ∈ tracelessCorner F p) :
    P * Z * P⁻¹ ∈ tracelessCorner F p := by
  obtain ⟨⟨Y,hy⟩,hl,hr,ht⟩ := hz
  have hi : P⁻¹ * p = p * P⁻¹ := by
    apply h.left.isUnit.mul_right_inj.mp
    rw [← Matrix.mul_assoc, pd_mul_inv h.left, Matrix.one_mul, ← Matrix.mul_assoc, a.comm,
      Matrix.mul_assoc, pd_mul_inv h.left, Matrix.mul_one]
  refine ⟨⟨_,h.normalize hy⟩,?_,?_,?_⟩
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← a.comm, Matrix.mul_assoc P p Z, hl]
  · rw [Matrix.mul_assoc, hi, ← Matrix.mul_assoc, Matrix.mul_assoc P, hr]
  · rw [trace_mul_cycle, pd_inv_mul h.left, Matrix.one_mul, ht]

theorem vanishes (hz : X ∈ tracelessCorner F p) : X = 0 := by
  by_contra hn
  let V := tracelessCorner F p
  let T : Module.End ℂ (Sq A) := (LinearMap.mulRight ℂ P⁻¹).comp (LinearMap.mulLeft ℂ P)
  let t : Module.End ℂ V := T.restrict (a.stable h)
  have hn' : (⟨X,hz⟩ : V) ≠ 0 := fun e => hn (congrArg Subtype.val e)
  have hnt : Nontrivial V := ⟨_,_,hn'⟩
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue t
  obtain ⟨Y,hY⟩ := hc.exists_hasEigenvector
  have he : P * Y.val * P⁻¹ = c • Y.val := congrArg Subtype.val hY.apply_eq_smul
  have hs : P * Y.val = c • (Y.val * P) := by
    rw [← Matrix.smul_mul, ← he, Matrix.mul_assoc, pd_inv_mul h.left, Matrix.mul_one]
  exact hY.2 (Subtype.ext (a.no_eigen h.left Y.property hs))

/-- The commuting atom is minimal even in the full algebra. -/
theorem scalar (hx : Linked F X) (hl : p * X = X) (hr : X * p = X) :
    ∃ c : ℂ, X = c • p := by
  let c := X.trace / p.trace
  refine ⟨c, sub_eq_zero.mp (a.vanishes h (X := X - c • p) ?_)⟩
  refine ⟨hx.sub (a.linked.smul c), ?_, ?_, ?_⟩
  · rw [Matrix.mul_sub, hl, Matrix.mul_smul, a.proj.idem]
  · rw [Matrix.sub_mul, hr, Matrix.smul_mul, a.proj.idem]
  · rw [trace_sub, trace_smul, smul_eq_mul, div_mul_cancel₀ _ (a.proj.tr_ne a.ne), sub_self]

end Atom
end Holant
