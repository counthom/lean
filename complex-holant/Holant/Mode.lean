import Holant.Complex
import Mathlib.Analysis.Matrix.Order

/-!
# The finite power in a diagonal sector

For a Hermitian transfer matrix there are no nilpotent modes. If a positive
power has rank at most one and the powers have a nonzero limit, the transfer
matrix itself is the limiting projection. The rank test here is applied to a
finite, positive definite, partially exchanged gate.
-/

open Matrix Filter Topology
open scoped ComplexOrder Kronecker
noncomputable section

namespace Holant
variable {I S U : Type}

abbrev Sq (I : Type) := Matrix I I ℂ

section Positive
variable [Fintype I]

/-- Openness relative to the real subspace of Hermitian matrices. -/
theorem eventually_posDef {D : Sq I} (hD : D.PosDef) :
    ∀ᶠ M in 𝓝 D, M.IsHermitian → M.PosDef := by
  classical
  have he : ∀ᶠ M in 𝓝 D, ∀ v ∈ Metric.sphere (0 : I → ℂ) 1,
      0 < (star v ⬝ᵥ M *ᵥ v).re := by
    refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually ?_
    intro v hv
    have hc : Continuous (fun z : Sq I × (I → ℂ) =>
        (star z.2 ⬝ᵥ z.1 *ᵥ z.2).re) := by fun_prop
    apply hc.continuousAt.eventually (lt_mem_nhds ?_)
    exact hD.re_dotProduct_pos (by change v ≠ 0; intro h; simp [h] at hv)
  filter_upwards [he] with M hm hM
  apply PosDef.of_dotProduct_mulVec_pos hM
  intro v hv
  refine Complex.pos_iff.mpr ⟨?_, ?_⟩
  · have hn := hm (‖v‖⁻¹ • v) (by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)])
    simp only [star_smul, star_trivial, mulVec_smul, smul_dotProduct,
      dotProduct_smul, Complex.real_smul, Complex.re_ofReal_mul] at hn
    exact pos_of_mul_pos_right (pos_of_mul_pos_right hn (by positivity)) (by positivity)
  · symm
    rw [← Complex.conj_eq_iff_im, starRingEnd_apply,
      ← star_dotProduct (M *ᵥ v) v]
    simp only [star_mulVec, hM.eq, ← dotProduct_mulVec]

end Positive

section Persistent
variable [Fintype I] [DecidableEq I] {K P : Sq I}

theorem left_fixed_of_pow_tendsto
    (hl : Tendsto (fun n : ℕ => K ^ n) atTop (𝓝 P)) : K * P = P := by
  apply tendsto_nhds_unique (tendsto_const_nhds.mul hl)
  simpa only [Function.comp_def, pow_succ'] using hl.comp (tendsto_add_atTop_nat 1)

/-- No nontrivial Jordan blocks at zero. -/
theorem kill_of_pow_kill (hK : K.IsHermitian) (n : ℕ) {X : Sq I}
    (h : K ^ n * X = 0) : K * X = 0 := by
  induction n with
  | zero => simp at h; simp [h]
  | succ n ih =>
    cases n with
    | zero => simpa using h
    | succ n =>
      apply ih
      rw [← conjTranspose_mul_self_eq_zero, conjTranspose_mul, conjTranspose_pow, hK.eq,
        Matrix.mul_assoc, ← Matrix.mul_assoc (K ^ _), ← pow_add,
        show n + 1 + (n + 1) = n + (n + 1 + 1) by omega, pow_add, Matrix.mul_assoc, h]
      simp

theorem eq_limit_of_outer_pow (hK : K.IsHermitian)
    (hl : Tendsto (fun n : ℕ => K ^ n) atTop (𝓝 P)) (hne : P ≠ 0)
    {n : ℕ} (hr : ∃ v w : I → ℂ, ∀ i j, (K ^ n) i j = v i * w j) :
    K = P := by
  obtain ⟨v,w,hw⟩ := hr
  have hh : K ^ n = vecMulVec v w := Matrix.ext hw
  have hp := left_fixed_of_pow_tendsto hl
  have hnp : K ^ n * P = P := by
    clear hh hw
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Matrix.mul_assoc, ih, hp]
  rw [hh, vecMulVec_mul] at hnp
  have hwp : w ᵥ* P ≠ 0 := by
    intro he
    apply hne
    rw [← hnp, he]
    ext
    simp
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hwp
  change (w ᵥ* P) j ≠ 0 at hj
  have hk : K *ᵥ v = v := by
    have hv : vecMulVec (K *ᵥ v) (w ᵥ* P) = vecMulVec v (w ᵥ* P) := by
      rw [← mul_vecMulVec, hnp, hp]
    exact funext fun i => mul_right_cancel₀ hj (congrArg (fun M => M i j) hv)
  have he : K ^ n * (K - 1) = 0 := by
    rw [mul_sub, mul_one, sub_eq_zero, ← pow_succ, pow_succ', hh, mul_vecMulVec, hk]
  have hid := kill_of_pow_kill hK n he
  rw [mul_sub, mul_one, sub_eq_zero] at hid
  have ht : ∀ᶠ m : ℕ in atTop, K = K ^ m := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih => rw [pow_succ, ← ih, hid]
  exact tendsto_nhds_unique tendsto_const_nhds (hl.congr' (Filter.EventuallyEq.symm ht))

end Persistent

section Exchange

variable [DecidableEq S] (S)
def exchanged (K : Sq (U × U)) : Sq ((S × U) × S × U) :=
  Matrix.of (unswap S (U := U) (R := ℂ) K)

theorem exchanged_apply (K : Sq (U × U)) (a b d e : S) (i j k l : U) :
    exchanged S K ((a,i),(b,l)) ((d,j),(e,k)) =
      if a = d ∧ b = e then K (i,j) (k,l) else 0 :=
  unswap_entry (R := ℂ) (U := U) K a b d e i j k l

def line (X Y : Sq U) : Sq (U × U) :=
  Matrix.of fun i k => X i.1 i.2 * Y k.2 k.1

theorem exchanged_line (X Y : Sq U) :
    exchanged S (line X Y) =
      ((1 : Sq S) ⊗ₖ X) ⊗ₖ ((1 : Sq S) ⊗ₖ Y) := by
  ext ⟨⟨a,i⟩,⟨b,l⟩⟩ ⟨⟨d,j⟩,⟨e,k⟩⟩
  rw [exchanged_apply]
  simp only [Matrix.of_apply, line, kroneckerMap_apply, one_apply]
  by_cases ha : a = d <;> by_cases hb : b = e <;> simp [ha, hb]

theorem continuous_exchanged : Continuous (exchanged S (U := U)) := by
  apply continuous_matrix
  rintro ⟨⟨a,i⟩,⟨b,l⟩⟩ ⟨⟨d,j⟩,⟨e,k⟩⟩
  simp only [exchanged_apply]
  exact ((continuous_id' (X := Sq (U × U))).matrix_elem (i,j) (k,l)).if_const _ continuous_const

variable {S} [Fintype U] [DecidableEq U]

theorem starPreserving_pow {K : Sq (U × U)}
    (hK : StarPreserving (U := U) (R := ℂ) star K) (n : ℕ) :
    StarPreserving (U := U) (R := ℂ) star (K ^ n) := by
  induction n with
  | zero =>
    intro i j k l
    simp [one_apply, and_comm]
  | succ n ih =>
    intro i j k l
    rw [pow_succ, mul_apply, mul_apply, star_sum]
    refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ ?_
    rintro ⟨a,b⟩
    rw [star_mul, mul_comm, ih i j b a, hK b a k l]
    rfl

variable [Fintype S] [Nonempty U]

/-- A nontrivial decaying mode produces a positive definite nonproduct
at some **finite** positive power. No closure under taking limits of gates. -/
theorem finite_witness (s : S) {K : Sq (U × U)}
    (hK : K.IsHermitian) (hs : StarPreserving (U := U) (R := ℂ) star K)
    {X Y : Sq U} (hx : X.PosDef) (hy : Y.PosDef)
    (ht : Tendsto (fun n : ℕ => K ^ n) atTop (𝓝 (line X Y)))
    (hne : K ≠ line X Y) :
    ∃ n : ℕ, 0 < n ∧ (exchanged S (K ^ n)).PosDef ∧
      ¬ Factors (A := S × U) (B := S × U) (R := ℂ) (exchanged S (K ^ n)) := by
  have hp : (exchanged S (line X Y)).PosDef := by
    rw [exchanged_line]
    exact (PosDef.one.kronecker hx).kronecker (PosDef.one.kronecker hy)
  have he := ((continuous_exchanged S).continuousAt.tendsto.comp ht).eventually
    (eventually_posDef hp)
  obtain ⟨n, hn, hh⟩ := ((eventually_gt_atTop 0).and he).exists
  refine ⟨n, hn, hh (unswap_isHermitian _ _ (starPreserving_pow hs n)), ?_⟩
  intro hf
  apply hne
  apply eq_limit_of_outer_pow hK ht _ (outer_of_unswap_factors s hf)
  intro h
  obtain ⟨u⟩ := ‹Nonempty U›
  have hpos := hp.diag_pos (i := ((s,u),(s,u)))
  rw [exchanged_apply, h] at hpos
  simp at hpos

end Exchange
end Holant
