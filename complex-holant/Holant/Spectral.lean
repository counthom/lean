import Holant.Interpolation
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Spectral instances of rule 3

All closure statements below use positive powers of a single gate. They
therefore apply to the prescribed words in rule 3, even without the extra
scalar. Choice of frames in the spectral theorem is confined to the proof.
-/

open Matrix MvPolynomial Filter Topology
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Holant
open Classical

variable {I : Type}

def entries (A : Sq I) (i : I × I) : ℂ := A i.1 i.2

theorem continuous_entries : Continuous (entries (I := I)) :=
  continuous_pi fun i => continuous_id'.matrix_elem i.1 i.2

/-- A point of the Zariski closure of the positive powers of A. -/
def PowerPoint [Fintype I] [DecidableEq I] (A B : Sq I) : Prop :=
  B ∈ zClosure entries (Set.range fun n : ℕ => A ^ (n + 1))

/-- The extension at zero is always zero, even for zero or negative exponents. -/
def weight (r : ℝ) : ℂ →*₀ ℂ where
  toFun z := if z = 0 then 0 else ↑(‖z‖ ^ r)
  map_one' := by simp
  map_zero' := by simp
  map_mul' z w := by
    by_cases hz : z = 0
    · simp [hz]
    by_cases hw : w = 0
    · simp [hw]
    simp [hz, hw, mul_ne_zero hz hw, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]

theorem weight_nonneg (r : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    weight r x = if x = 0 then 0 else (↑(x ^ r) : ℂ) := by
  simp [weight, Complex.norm_real, abs_of_nonneg hx]

variable [Fintype I] [DecidableEq I] {A B : Sq I}

theorem powerPoint_of_limit (h : Tendsto (fun n : ℕ => A ^ n) atTop (𝓝 B)) :
    PowerPoint A B := by
  intro p hp
  have hc := (p.continuous_eval.comp continuous_entries).continuousAt.tendsto.comp
    (h.comp (tendsto_add_atTop_nat 1))
  apply tendsto_nhds_unique hc
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hp _ ⟨n,rfl⟩).symm)

/-- Conjugate a diagonal substitution. -/
def diagIn (U : unitary (Sq I)) (d : I → ℂ) :=
  Unitary.conjStarAlgAut ℂ (Sq I) U (diagonal d)

theorem diagIn_mul (U : unitary (Sq I)) (d e : I → ℂ) :
    diagIn U d * diagIn U e = diagIn U (fun i => d i * e i) := by
  rw [diagIn, diagIn, ← map_mul, diagonal_mul_diagonal]; rfl

theorem diagIn_pow (U : unitary (Sq I)) (d : I → ℂ) (n : ℕ) :
    diagIn U d ^ n = diagIn U (fun i => d i ^ n) := by
  rw [diagIn, ← map_pow, diagonal_pow]; rfl

theorem diagIn_entry (U : unitary (Sq I)) (d : I → ℂ) (i j : I) :
    diagIn U d i j = ∑ t, ((U : Sq I) i t * star ((U : Sq I) j t)) * d t := by
  rw [diagIn, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, mul_apply]
  exact Finset.sum_congr rfl fun t _ => by rw [mul_diagonal, conjTranspose_apply]; ring

theorem PowerPoint.diagIn_map (φ : ℂ →*₀ ℂ) (U : unitary (Sq I)) (d : I → ℂ) :
    PowerPoint (diagIn U d) (diagIn U (φ ∘ d)) := by
  unfold PowerPoint
  apply Reweight.closure (φ := φ)
  rintro ⟨i,j⟩
  refine ⟨I, inferInstance, fun t => (U : Sq I) i t * star ((U : Sq I) j t), d, ?_, ?_⟩
  · intro n
    exact (congrArg (fun M : Sq I => M i j) (diagIn_pow U d (n+1))).trans (diagIn_entry ..)
  · exact diagIn_entry ..

theorem PowerPoint.diagonal_map (φ : ℂ →*₀ ℂ) (d : I → ℂ) :
    PowerPoint (diagonal d) (diagonal (φ ∘ d)) := by
  simpa [diagIn, Unitary.conjStarAlgAut_apply] using PowerPoint.diagIn_map φ 1 d

theorem PowerPoint.conjugate (d : I → ℂ) :
    PowerPoint (diagonal d) (diagonal fun i => star (d i)) :=
  PowerPoint.diagonal_map (starRingEnd ℂ).toMonoidWithZeroHom d

theorem PowerPoint.reciprocal (d : I → ℂ) :
    PowerPoint (diagonal d) (diagonal fun i => (d i)⁻¹) :=
  PowerPoint.diagonal_map invMonoidWithZeroHom d

theorem PowerPoint.support_diag (d : I → ℂ) :
    PowerPoint (diagonal d) (diagonal fun i => if d i = 0 then 0 else 1) := by
  simpa [Function.comp_def, weight] using PowerPoint.diagonal_map (weight 0) d

/-- Real powers of the nonnegative eigenvalues on the support. -/
def onSupport (h : A.PosSemidef) (r : ℝ) :=
  diagIn h.1.eigenvectorUnitary fun i =>
    if h.1.eigenvalues i = 0 then 0 else (↑(h.1.eigenvalues i ^ r) : ℂ)

theorem PowerPoint.onSupport_pow (h : A.PosSemidef) (r : ℝ) :
    PowerPoint A (onSupport h r) := by
  have hs : A = diagIn h.1.eigenvectorUnitary (fun i => ↑(h.1.eigenvalues i)) :=
    h.1.spectral_theorem
  have hh := PowerPoint.diagIn_map (weight r) h.1.eigenvectorUnitary
    (fun i => ↑(h.1.eigenvalues i))
  rw [← hs] at hh
  simpa only [onSupport, Function.comp_def, weight_nonneg r (h.eigenvalues_nonneg _)] using hh

theorem diagIn_psd (U : unitary (Sq I)) (d : I → ℂ) (h : ∀ i, 0 ≤ d i) :
    (diagIn U d).PosSemidef := (posSemidef_diagonal_iff.mpr h).mul_mul_conjTranspose_same _

theorem sqrt_eq_diag (h : A.PosSemidef) : CFC.sqrt A = diagIn h.1.eigenvectorUnitary (fun i => ↑(Real.sqrt (h.1.eigenvalues i))) := by
  refine (CFC.sqrt_eq_iff _ _ h.nonneg (diagIn_psd _ _ fun i => ?_).nonneg).mpr ?_
  · exact_mod_cast Real.sqrt_nonneg _
  · rw [diagIn_mul]
    simp only [← Complex.ofReal_mul, Real.mul_self_sqrt (h.eigenvalues_nonneg _)]
    exact h.1.spectral_theorem.symm

theorem PowerPoint.sqrt (h : A.PosSemidef) : PowerPoint A (CFC.sqrt A) := by
  have hs : A = diagIn h.1.eigenvectorUnitary (fun i => ↑(h.1.eigenvalues i)) :=
    h.1.spectral_theorem
  have hh := PowerPoint.diagIn_map (weight (1/2)) h.1.eigenvectorUnitary
    (fun i => ↑(h.1.eigenvalues i))
  rw [← hs] at hh
  have he (x : ℝ) (hx : 0 ≤ x) : weight (1/2) x = ↑(Real.sqrt x) := by
    rw [weight_nonneg _ hx, Real.sqrt_eq_rpow]
    split
    · subst x; simp
    · rfl
  simp only [Function.comp_def, he _ (h.eigenvalues_nonneg _)] at hh
  rw [sqrt_eq_diag h]
  exact hh

/-- A support projection fixes the range and kills the kernel. A generalized
inverse witnesses both identities without quantifying over subspaces. -/
structure SupportProjection (A P : Sq I) : Prop where
  hermitian : P.IsHermitian
  idem : P * P = P
  fixes : P * A = A
  factors : ∃ J : Sq I, A * J = P

theorem support_available (h : A.PosSemidef) :
    ∃ P : Sq I, PowerPoint A P ∧ SupportProjection A P := by
  let U := h.1.eigenvectorUnitary
  let d : I → ℂ := fun i => ↑(h.1.eigenvalues i)
  have he : A = diagIn U d := h.1.spectral_theorem
  let f : I → ℂ := fun i => if d i = 0 then 0 else 1
  refine ⟨diagIn U f, ?_, (diagIn_psd _ _ ?_).isHermitian, ?_, ?_, ?_⟩
  · rw [he]
    simpa [f, Function.comp_def, weight] using PowerPoint.diagIn_map (weight 0) U d
  · intro i
    unfold f
    split <;> simp
  · rw [diagIn_mul]
    congr 1
    funext i
    unfold f
    split <;> simp
  · rw [he, diagIn_mul]
    congr 1
    funext i
    unfold f
    split <;> simp_all only [zero_mul, one_mul]
  · refine ⟨diagIn U fun i => (d i)⁻¹, ?_⟩
    rw [he, diagIn_mul]
    congr 1
    funext i
    by_cases hz : d i = 0 <;> simp [f, hz]

theorem pow_mul_of_fixed {A X : Sq I} (h : A * X = X) (n : ℕ) : A ^ n * X = X := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Matrix.mul_assoc, ih, h]

theorem pow_mulVec_of_fixed {A : Sq I} {x : I → ℂ}
    (h : A *ᵥ x = x) (n : ℕ) : A ^ n *ᵥ x = x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', ← mulVec_mulVec, ih, h]

theorem fixed_iff_limit_fixed (hl : Tendsto (fun n : ℕ => A ^ n) atTop (𝓝 B)) (x : I → ℂ) :
    A *ᵥ x = x ↔ B *ᵥ x = x := by
  constructor
  · intro h
    have hc : Continuous (fun M : Sq I => M *ᵥ x) := by fun_prop
    apply tendsto_nhds_unique (hc.continuousAt.tendsto.comp hl)
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => (pow_mulVec_of_fixed h n).symm)
  · intro h
    calc A *ᵥ x = A *ᵥ (B *ᵥ x) := congrArg (A *ᵥ ·) h.symm
         _ = x := by rw [mulVec_mulVec, left_fixed_of_pow_tendsto hl, h]

theorem limit_idempotent (hl : Tendsto (fun n : ℕ => A ^ n) atTop (𝓝 B)) :
    B * B = B := by
  apply tendsto_nhds_unique (hl.mul tendsto_const_nhds)
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
    (pow_mul_of_fixed (left_fixed_of_pow_tendsto hl) n).symm)

/-- Convergence to the orthogonal projection onto the fixed space. -/
theorem power_limit_formula (h : A.PosSemidef) (hb : ∀ i, h.1.eigenvalues i ≤ 1) :
    Tendsto (fun n : ℕ => A ^ n) atTop
      (𝓝 (diagIn h.1.eigenvectorUnitary fun i => if h.1.eigenvalues i = 1 then 1 else 0)) := by
  let U := h.1.eigenvectorUnitary
  let d : I → ℂ := fun i => ↑(h.1.eigenvalues i)
  let f : I → ℂ := fun i => if h.1.eigenvalues i = 1 then 1 else 0
  have he : A = diagIn U d := h.1.spectral_theorem
  have hf : Tendsto (fun n : ℕ => fun i => d i ^ n) atTop (𝓝 f) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    by_cases hi : h.1.eigenvalues i = 1
    · simp [d, f, hi]
    · have hlt := lt_of_le_of_ne (hb i) hi
      have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (h.eigenvalues_nonneg i) hlt
      simpa [d, f, hi, Function.comp_def] using
        (Complex.continuous_ofReal.continuousAt.tendsto.comp ht)
  have hc : Continuous (diagIn U) := by
    unfold diagIn
    simp only [Unitary.conjStarAlgAut_apply]
    fun_prop
  change Tendsto (fun n : ℕ => A ^ n) atTop (𝓝 (diagIn U f))
  rw [he]
  simp only [diagIn_pow]
  exact hc.continuousAt.tendsto.comp hf

theorem power_limit (h : A.PosSemidef) (hb : ∀ i, h.1.eigenvalues i ≤ 1) :
    ∃ P : Sq I, Tendsto (fun n : ℕ => A ^ n) atTop (𝓝 P) ∧ PowerPoint A P ∧
      P.PosSemidef ∧ P * P = P ∧ ∀ x, A *ᵥ x = x ↔ P *ᵥ x = x := by
  have ht := power_limit_formula h hb
  refine ⟨_, ht, powerPoint_of_limit ht, diagIn_psd _ _ ?_, limit_idempotent ht,
    fixed_iff_limit_fixed ht⟩
  intro i
  split <;> simp

end Holant
