import Holant.Central
import Holant.CodeField

/-!
# Removing multiplicities from the conditional swap

The square of the realigned trace projection is a sum of disjoint
idempotents with positive rational weights. A power specialization
gives its inverse square root on the image. No orthogonality is needed.
-/
open Matrix
open scoped Kronecker
noncomputable section
namespace Holant
open Classical

variable {A : Type} [Fintype A] [DecidableEq A] {S : Subalgebra ℂ (Sq A)}
  {k : Subfield ℂ} {Γ : Menu} {a : Bundle A}

theorem trace_rank_idem {M : Sq A} (h : IsIdempotentElem M) : M.trace = (M.rank : ℂ) := by
  have hp : IsIdempotentElem (Matrix.toLin' M) := h.map Matrix.toLinAlgEquiv'
  have he := (LinearMap.IsIdempotentElem.isProj_range _ hp).trace
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ A)] at he
  change (LinearMap.toMatrix' (Matrix.toLin' M)).trace = (M.rank : ℂ) at he
  rw [LinearMap.toMatrix'_toLin'] at he
  exact he

theorem reweight_square (n : ℕ) :
    weight (-(1/2)) (((n : ℂ)⁻¹)^2) = n := by
  by_cases hn : n = 0
  · simp [hn]
  have hp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [show ((n : ℂ)⁻¹)^2 = ↑(((n : ℝ)⁻¹)^2) by push_cast; rfl,
    weight_nonneg _ (sq_nonneg _),ite_eq_right (by positivity), Real.rpow_neg (sq_nonneg _),
    ← Real.sqrt_eq_rpow,Real.sqrt_sq (by positivity),inv_inv,Complex.ofReal_natCast]

namespace MatrixSystem
variable (d : MatrixSystem S)

def same (f : d.X → ℂ) := ∑ x, f x • (d.central x ⊗ₖ d.central x)

theorem exchange_sq (f : d.X → ℂ) :
    d.exchange f * d.exchange f = d.same (fun x => (f x)^2) := by
  conv_lhs => arg 2; unfold exchange
  simp only [Matrix.mul_sum,Matrix.mul_smul,d.exchange_pair,smul_smul]
  simp only [same,d.central_eq,sum_kron,kron_sum,Finset.smul_sum,pow_two]

theorem same_pair (f : d.X → ℂ) (x i j) :
    d.same f * (d.E x i j ⊗ₖ d.E x j i) = f x • (d.E x i j ⊗ₖ d.E x j i) := by
  rw [same,Matrix.sum_mul,Fintype.sum_eq_single x,Matrix.smul_mul,← mul_kronecker_mul,
    d.central_left,d.central_left]
  intro y hy
  have h : d.central y * d.E x i j = 0 := by
    conv_lhs => arg 2; rw [← d.central_left x i j]
    rw [← Matrix.mul_assoc,d.central_mul,ite_eq_right hy,Matrix.zero_mul]
  rw [Matrix.smul_mul,← mul_kronecker_mul,h,zero_kronecker,smul_zero]

theorem same_exchange : d.same d.multiplicity * realigned d.proj = d.exchange (fun _ => 1) := by
  rw [d.realigned_eq]
  simp only [exchange,Matrix.mul_sum,Matrix.mul_smul,d.same_pair,smul_smul,
    inv_mul_cancel₀ (d.mult_ne _)]

theorem same_mul (f g : d.X → ℂ) : d.same f * d.same g = d.same (fun x => g x * f x) := by
  conv_lhs => arg 2; unfold same
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Matrix.mul_smul,same,Matrix.sum_mul,Fintype.sum_eq_single x,
    Matrix.smul_mul,← mul_kronecker_mul,d.central_mul,ite_eq_left rfl,smul_smul]
  intro y hy
  rw [Matrix.smul_mul,← mul_kronecker_mul,d.central_mul,ite_eq_right hy,zero_kronecker,smul_zero]

theorem same_pow (f : d.X → ℂ) (n : ℕ) :
    d.same f ^ (n + 1) = d.same (fun x => f x ^ (n+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',ih,d.same_mul]
    simp only [pow_succ]

theorem same_reweight (φ : ℂ →*₀ ℂ) (f : d.X → ℂ) :
    PowerPoint (d.same f) (d.same (fun x => φ (f x))) := by
  unfold PowerPoint
  apply Reweight.closure (φ := φ)
  intro i
  refine ⟨d.X,inferInstance,fun x => (d.central x ⊗ₖ d.central x) i.1 i.2,f,?_,?_⟩
  · intro n
    dsimp only
    rw [d.same_pow]
    simp only [entries,same,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,mul_comm]
  · simp only [entries,same,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,mul_comm]

theorem unweight :
    PowerPoint (realigned d.proj * realigned d.proj) (d.same d.multiplicity) := by
  rw [d.realigned_eq,d.exchange_sq]
  have e : (fun x => weight (-(1/2)) (((d.multiplicity x)⁻¹)^2)) = d.multiplicity := by
    funext x
    unfold multiplicity
    rw [trace_rank_idem (d.E_idem _ _),reweight_square]
  have hh := d.same_reweight (weight (-(1/2))) (fun x => (d.multiplicity x)⁻¹ ^ 2)
  rw [e] at hh
  exact hh

theorem exchange_admits [IsAlgClosed k] (hg : Γ.over k)
    (h : Admits k Γ (ends a) (ends a) d.proj) :
    Admits k Γ (a ⊙ₕ a) (a ⊙ₕ a) (d.exchange (fun _ => 1)) := by
  have ha := (h.realign.stable d.proj_support).over hg
  have hc : ∀ x, Over k (d.central x) := d.sectors.over ha
  have hs : Over k (d.same d.multiplicity) := by
    apply Over.sum
    intro x
    apply ((hc x).kron (hc x)).scale
    unfold multiplicity
    rw [trace_rank_idem (d.E_idem _ _)]
    exact natCast_mem k _
  rw [← d.same_exchange]
  exact ((h.realign.mul h.realign).power d.unweight hs).mul h.realign

end MatrixSystem
end Holant
