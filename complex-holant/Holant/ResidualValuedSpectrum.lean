import Holant.ResidualReturnLattice
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.RingTheory.Polynomial.Tower

/-!
# From a common eigenvalue valuation to an integral return

After determinant normalization the product of the eigenvalues is one.
If their valuations agree, each is a unit. The characteristic polynomial
then supplies a monic annihilator over the valuation ring.
-/

namespace Holant.Residual
open Matrix Classical Polynomial
noncomputable section

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D]
  {O : ValuationSubring K} {M : Matrix D D K}

/-- Constant valuation on the eigenvalues in a splitting field. -/
def UniformValue (O : ValuationSubring K) (M : Matrix D D K) :=
  ∀ x ∈ spectrum K M, ∀ y ∈ spectrum K M, O.valuation x = O.valuation y

namespace UniformValue
variable (h : UniformValue O M)
include h

theorem smul {c : K} (hc : c ≠ 0) : UniformValue O (c • M) := by
  have he (z : K) (hz : z ∈ spectrum K (c • M)) : z / c ∈ spectrum K M := by
    rw [spectrum.mem_iff] at hz ⊢
    intro hy
    apply hz
    have hh : algebraMap K (Matrix D D K) z - c • M =
        c • (algebraMap K (Matrix D D K) (z / c) - M) := by
      rw [smul_sub, Algebra.smul_def c (algebraMap K (Matrix D D K) _), ← map_mul, mul_div_cancel₀ _ hc]
    rw [hh, isUnit_iff_isUnit_det, det_smul]
    exact ((isUnit_iff_ne_zero.mpr hc).pow _).mul ((isUnit_iff_isUnit_det _).mp hy)
  intro x hx y hy
  have hh := congrArg (O.valuation c * ·) (h _ (he x hx) _ (he y hy))
  simpa only [← map_mul, mul_div_cancel₀ _ hc] using hh

theorem value_one (hs : M.charpoly.Splits) (hd : M.det = 1)
    {x : K} (hx : x ∈ M.charpoly.roots) : O.valuation x = 1 := by
  have hu {u : K} (hu : u ∈ M.charpoly.roots) : u ∈ spectrum K M :=
    mem_spectrum_iff_isRoot_charpoly.mpr ((mem_roots M.charpoly_monic.ne_zero).mp hu)
  have he := congrArg O.valuation hd
  rw [det_eq_prod_roots_charpoly_of_splits hs, _root_.map_multiset_prod, map_one] at he
  have hh : Multiset.map O.valuation M.charpoly.roots =
      Multiset.map (fun _ => O.valuation x) M.charpoly.roots :=
    Multiset.map_congr rfl fun y hy => h _ (hu hy) _ (hu hx)
  rw [hh, Multiset.map_const', Multiset.prod_replicate] at he
  have hn : M.charpoly.roots.card ≠ 0 := (Multiset.card_pos.mpr
    (by intro hz; rw [hz] at hx; exact Multiset.notMem_zero _ hx)).ne'
  exact (pow_eq_one_iff_of_nonneg (show 0 ≤ O.valuation x from zero_le) hn).mp he

theorem integral (hs : M.charpoly.Splits) (hd : M.det = 1) : IsIntegral O M := by
  let a (x : K) : O := if hx : x ∈ O then ⟨x, hx⟩ else 0
  have ha (x : K) (hx : x ∈ M.charpoly.roots) : (a x : K) = x := by
    have hh : x ∈ O := (O.valuation_le_one_iff _).mp (h.value_one hs hd hx).le
    simp [a, hh]
  let f : O[X] := (M.charpoly.roots.map (fun x => X - C (a x))).prod
  have he : f.map (algebraMap O K) = M.charpoly := by
    rw [show f = _ from rfl, Polynomial.map_multiset_prod, Multiset.map_map]
    refine Eq.trans ?_ (hs.eq_prod_roots_of_monic M.charpoly_monic).symm
    apply congrArg Multiset.prod
    apply Multiset.map_congr rfl
    intro y hy
    rw [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    exact congrArg (fun z => X - C z) (ha _ hy)
  have hz : aeval M f = 0 := by
    rw [← aeval_map_algebraMap K, he, aeval_self_charpoly]
  exact ⟨f, monic_multiset_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _), hz⟩

end UniformValue

theorem normalize_det [IsAlgClosed K] [Nonempty D] (h : IsUnit M) :
    ∃ c : K, c ≠ 0 ∧ (c • M).det = 1 := by
  have hd := ((isUnit_iff_isUnit_det _).mp h).ne_zero
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq M.det⁻¹ (Fintype.card_pos (α := D))
  refine ⟨c, ?_, by rw [det_smul, hc, inv_mul_cancel₀ hd]⟩
  intro he
  rw [he, zero_pow Fintype.card_ne_zero] at hc
  exact inv_ne_zero hd hc.symm

theorem Returns.frame_of_uniform [IsAlgClosed K] [Nonempty D] {r : Returns D K} {n : ℕ}
    (hn : 0 < n) (hm : r.atLength n M) (hu : UniformValue O M) :
    ∃ B : Matrix D D K, IsUnit B ∧
      ∀ {l P}, r.atLength l P → Unimodular O (B⁻¹ * P * B) :=
  integral_frame hn hm (hu.integral (IsAlgClosed.splits _) (r.det hm))

end
end Holant.Residual
