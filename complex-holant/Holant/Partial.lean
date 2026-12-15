import Holant.Corners

/-! # Partial isometries between minimal projections -/

open Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Holant
open Classical

variable {A B I : Type} [Fintype A] [Fintype B] {F : I → Matrix B A ℂ}
  {X T S P p q r : Sq A} {U Y Q : Sq B}

/-- A partial isometry in the algebra, with specified final and initial
projections. Including the support equations makes compositions direct. -/
structure Bridge (F : I → Matrix B A ℂ) (p q T : Sq A) : Prop where
  linked : Linked F T
  final : T * Tᴴ = p
  initial : Tᴴ * T = q
  left : p * T = T
  right : T * q = T

namespace Bridge

theorem refl (h : OrthProj p) (e : Linked F p) : Bridge F p p p :=
  ⟨e,by rw [h.herm.eq,h.idem],by rw [h.herm.eq,h.idem],h.idem,h.idem⟩

theorem adj (h : Bridge F p q T) : Bridge F q p Tᴴ := by
  refine ⟨h.linked.adj, ?_, ?_, ?_, ?_⟩
  · rw [conjTranspose_conjTranspose, h.initial]
  · rw [conjTranspose_conjTranspose, h.final]
  · have hq : q.IsHermitian := by rw [← h.initial]; exact isHermitian_conjTranspose_mul_self _
    simpa only [conjTranspose_mul,hq.eq] using congrArg Matrix.conjTranspose h.right
  · have hp : p.IsHermitian := by rw [← h.final]; exact isHermitian_mul_conjTranspose_self _
    simpa only [conjTranspose_mul,hp.eq] using congrArg Matrix.conjTranspose h.left

theorem mul (h : Bridge F p q T) (g : Bridge F q r S) : Bridge F p r (T * S) := by
  refine ⟨h.linked.mul g.linked, ?_, ?_, ?_, ?_⟩
  · rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc T S, g.final, h.right, h.final]
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Tᴴ T, h.initial, g.left, g.initial]
  · rw [← Matrix.mul_assoc, h.left]
  · rw [Matrix.mul_assoc, g.right]

theorem ne (h : Bridge F p q T) (hp : p ≠ 0) : T ≠ 0 :=
  fun hz => hp (by rw [← h.final, hz, Matrix.zero_mul])

end Bridge

theorem gram_scalar_pos {t : ℂ} (hq : OrthProj q) (hn : q ≠ 0)
    (hx : X ≠ 0) (he : Xᴴ * X = t • q) : 0 < t := by
  have ha : 0 < (Xᴴ * X).trace := lt_of_le_of_ne (posSemidef_conjTranspose_mul_self X).trace_nonneg
    (Ne.symm (mt trace_conjTranspose_mul_self_eq_zero_iff.mp hx))
  have hb : 0 < q.trace := lt_of_le_of_ne hq.psd.trace_nonneg (Ne.symm (hq.tr_ne hn))
  have ht := congrArg Matrix.trace he
  rw [trace_smul, smul_eq_mul] at ht
  rw [(eq_div_iff hb.ne').mpr ht.symm]
  exact cdiv_pos ha hb

theorem gram_rescale {t : ℂ} (ht : 0 < t) (he : Xᴴ * X = t • q) :
    ∃ c : ℂ, c ≠ 0 ∧ (c • X)ᴴ * (c • X) = q := by
  have hr := (Complex.pos_iff.mp ht).1
  have hte : (↑t.re : ℂ) = t := Complex.ext rfl (Complex.pos_iff.mp ht).2
  let z : ℂ := ↑(Real.sqrt t.re)
  have hz : z ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr).ne'
  have hez : z * z = t := by
    unfold z
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr.le, hte]
  have hs : star z = z := Complex.conj_ofReal _
  refine ⟨z⁻¹, inv_ne_zero hz, ?_⟩
  rw [conjTranspose_smul, star_inv₀, hs, Matrix.smul_mul, Matrix.mul_smul, he,
      smul_smul, smul_smul, ← mul_inv, hez, inv_mul_cancel₀ ht.ne', one_smul]

variable [Fintype I] (h : Balanced F P Q) (a : Atom F P p) (b : Atom F P q)

include h a in
theorem Bridge.scalar (g : Bridge F p q T) (hx : Linked F X)
    (hl : p * X = X) (hr : X * q = X) : ∃ c : ℂ, X = c • T := by
  obtain ⟨c,hc⟩ := a.scalar h (hx.mul g.linked.adj)
    (by rw [← Matrix.mul_assoc, hl])
    (by rw [Matrix.mul_assoc, g.adj.right])
  refine ⟨c, ?_⟩
  calc X = X * Tᴴ * T := by rw [Matrix.mul_assoc, g.initial, hr]
       _ = c • T := by rw [hc, Matrix.smul_mul, g.left]

include h a b in
theorem bridge_of_nonzero (hx : Linked F X) (hl : p * X = X) (hr : X * q = X)
    (hne : X ≠ 0) : ∃ T, Bridge F p q T := by
  have hr' : q * Xᴴ = Xᴴ := by
    simpa only [conjTranspose_mul, b.proj.herm.eq] using congrArg Matrix.conjTranspose hr
  obtain ⟨t,ht⟩ := b.scalar h (hx.adj.mul hx)
    (by rw [← Matrix.mul_assoc, hr']) (by rw [Matrix.mul_assoc, hr])
  obtain ⟨c,hc,he⟩ := gram_rescale (gram_scalar_pos b.proj b.ne hne ht) ht
  let T := c • X
  have hs : Linked F T := hx.smul c
  have hn : T ≠ 0 := smul_ne_zero hc hne
  have hp : p * T = T := by rw [show T = c • X from rfl, Matrix.mul_smul, hl]
  have hq : T * q = T := by rw [show T = c • X from rfl, Matrix.smul_mul, hr]
  have hp' : Tᴴ * p = Tᴴ := by
    simpa only [conjTranspose_mul, a.proj.herm.eq] using congrArg Matrix.conjTranspose hp
  obtain ⟨d,hd⟩ := a.scalar h (hs.mul hs.adj)
    (by rw [← Matrix.mul_assoc, hp]) (by rw [Matrix.mul_assoc, hp'])
  refine ⟨T,hs,?_,he,hp,hq⟩
  have hd1 : d = 1 := by
    apply smul_left_injective ℂ hn
    change d • T = (1 : ℂ) • T
    have hg : Tᴴ * T = q := he
    calc d • T = (d • p) * T := by rw [Matrix.smul_mul, hp]
         _ = (1 : ℂ) • T := by rw [← hd, Matrix.mul_assoc, hg, hq, one_smul]
  rwa [hd1, one_smul] at hd

include h a b in
theorem Bridge.weight (g : Bridge F p q T) (hu : Paired F T U) :
    ∃ c : ℂ, 0 < c ∧ P * T = c • (T * P) ∧ Q * U = c • (U * Q) := by
  have hn := h.normalize hu
  have hi : P⁻¹ * q = q * P⁻¹ := by
    apply h.left.isUnit.mul_right_inj.mp
    rw [← Matrix.mul_assoc, pd_mul_inv h.left, Matrix.one_mul, ← Matrix.mul_assoc, b.comm,
      Matrix.mul_assoc, pd_mul_inv h.left, Matrix.mul_one]
  obtain ⟨c,hc⟩ := g.scalar h a ⟨_, hn⟩
    (by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← a.comm, Matrix.mul_assoc P p T, g.left])
    (by rw [Matrix.mul_assoc, hi, ← Matrix.mul_assoc, Matrix.mul_assoc P, g.right])
  have hd : Q * U * Q⁻¹ = c • U := h.unique (hc ▸ hn) (hu.smul c)
  have hl : P * T = c • (T * P) := by
    rw [← Matrix.smul_mul, ← hc, Matrix.mul_assoc, pd_inv_mul h.left, Matrix.mul_one]
  exact ⟨c, weight_pos h.left (g.ne a.ne) hl, hl, by
    rw [← Matrix.smul_mul, ← hd, Matrix.mul_assoc, pd_inv_mul h.right, Matrix.mul_one]⟩

end Holant
