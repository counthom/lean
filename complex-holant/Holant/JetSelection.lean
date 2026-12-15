import Holant.Eliminate
import Holant.JetIdempotent

/-!
# Choosing a finite order that detects a regular multiplier

On a prime piece the coordinate ring embeds in all orders of the
completion together. A single finite order suffices for any specified
nonzero multiplier. Nonvanishing at the special point gives a unit at
every positive order.
-/

open Matrix MvPolynomial
noncomputable section
namespace Holant.Jets
open Classical Words

variable {I R : Type} [CommRing R] [Algebra ℂ R] {S : Set (I → ℂ)} {x : I → ℂ}

def Residue (e : R →ₐ[ℂ] ℂ) : Prop := ∃ d : ℕ, 0 < d ∧ RingHom.ker e.toRingHom ^ d = ⊥

theorem Residue.unit {e : R →ₐ[ℂ] ℂ} (h : Residue e) {z : R} (hz : e z ≠ 0) : IsUnit z := by
  obtain ⟨d,hd,he⟩ := h
  let c := algebraMap ℂ R (e z)⁻¹
  have hc : e (c * z) = 1 := by rw [map_mul,show e c = (e z)⁻¹ from e.commutes _,inv_mul_cancel₀ hz]
  have hi : 1 - c*z ∈ RingHom.ker e.toRingHom := RingHom.mem_ker.mpr (by simp [hc])
  have hn : IsNilpotent (1 - c*z) :=
    ⟨d,Ideal.mem_bot.mp (he ▸ Ideal.pow_mem_pow hi d)⟩
  have hu := hn.isUnit_one_sub
  rw [sub_sub_cancel] at hu
  exact isUnit_of_mul_isUnit_right hu

theorem quotient_residue (e : R →ₐ[ℂ] ℂ) {d : ℕ} (hd : 0 < d) :
    ∃ r : (R ⧸ RingHom.ker e.toRingHom ^ d) →ₐ[ℂ] ℂ,
      Residue r ∧ ∀ z, r (Ideal.Quotient.mkₐ ℂ _ z) = e z := by
  let J := RingHom.ker e.toRingHom
  let f := Ideal.Quotient.mkₐ ℂ (J^d)
  let r := Ideal.Quotient.liftₐ (J^d) e (fun _ hz =>
    RingHom.mem_ker.mp (Ideal.pow_le_self hd.ne' hz))
  have hr (z : R) : r (f z) = e z := rfl
  have hk : RingHom.ker r.toRingHom ≤ J.map f.toRingHom := by
    intro z hz
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (J^d) z
    exact Ideal.mem_map_of_mem f.toRingHom (show x ∈ J from hz)
  have hb : (J.map f.toRingHom)^d = ⊥ := by
    rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker]
    exact le_of_eq (Ideal.Quotient.mkₐ_ker ℂ (J^d)).symm
  exact ⟨r,⟨d,hd,le_bot_iff.mp ((Ideal.pow_right_mono hk d).trans hb.le)⟩,hr⟩

structure Jet (S : Set (I → ℂ)) (x : I → ℂ) (a : MvPolynomial I ℂ) where
  R : Type
  [ring : CommRing R]
  [alg : Algebra ℂ R]
  e : R →ₐ[ℂ] ℂ
  residue : Residue e
  v : I → R
  at_point : ∀ i, e (v i) = x i
  nonzero : aeval v a ≠ 0
  onto : Function.Surjective (aeval (R := ℂ) v)
  test : ∀ p : MvPolynomial I ℂ, (∀ t ∈ S, eval t p = 0) → aeval v p = 0

attribute [instance] Jet.ring Jet.alg

theorem select [Finite I] (hs : PrimeSet id S) (hx : x ∈ zClosure id S)
    {a : MvPolynomial I ℂ} (ha : Regular S a) : Nonempty (Jet S x a) := by
  let U := ideal id S
  have : U.IsPrime := hs.prime
  let f := Ideal.Quotient.mkₐ ℂ U
  let g := Ideal.Quotient.liftₐ U (aeval x) (fun _ hp => by
    rw [aeval_eq_eval]; exact hx _ (mem_ideal.mp hp))
  let J := RingHom.ker g.toRingHom
  obtain ⟨d,hd⟩ : ∃ d : ℕ, f a ∉ J ^ d := by
    by_contra! h
    have hh := Ideal.mem_iInf.mpr h
    rw [Ideal.iInf_pow_eq_bot_of_isDomain J (RingHom.ker_ne_top _),Ideal.mem_bot] at hh
    obtain ⟨t,ht,he⟩ := ha
    exact he (mem_ideal.mp (Ideal.Quotient.eq_zero_iff_mem.mp hh) t ht)
  obtain ⟨d,hd,hd'⟩ : ∃ n : ℕ, f a ∉ J ^ n ∧ 0 < n :=
    ⟨d+1,fun h => hd (Ideal.pow_le_pow_right (Nat.le_succ d) h),Nat.succ_pos d⟩
  obtain ⟨r,hr,hf⟩ := quotient_residue g hd'
  let l := (Ideal.Quotient.mkₐ ℂ (J^d)).comp f
  let v (i : I) := l (X i)
  have hv : aeval v = l := by ext; simp [v]
  refine ⟨⟨_,r,hr,v,fun i => ?_,?_,?_,fun p hp => ?_⟩⟩
  · exact (hf (f (X i))).trans (aeval_X x i)
  · rw [hv]
    exact fun h => hd (Ideal.Quotient.eq_zero_iff_mem.mp h)
  · rw [hv]
    exact (Ideal.Quotient.mkₐ_surjective ℂ (J^d)).comp (Ideal.Quotient.mkₐ_surjective ℂ U)
  rw [hv]
  have he : f p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (mem_ideal.mpr hp)
  rw [show l p = Ideal.Quotient.mkₐ ℂ (J^d) (f p) from rfl,he,map_zero]

end Holant.Jets
