import Holant.MatrixUnits

/-!
# Explicit trace projection on a semisimple algebra

The trace of a diagonal matrix unit is the multiplicity. For the proof
we only use that it is nonzero and the same throughout each block.
The inner product here is bilinear.
-/
open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Holant
open Classical

variable {A : Type} [Fintype A] [DecidableEq A] {S : Subalgebra ℂ (Sq A)}
namespace MatrixSystem
variable (d : MatrixSystem S)

def multiplicity (x : d.X) : ℂ :=
  let i := Classical.arbitrary (d.D x)
  (d.E x i i).trace

theorem mult_ne (x) : d.multiplicity x ≠ 0 := d.E_trace_ne _ _

theorem mult_eq (x i) : (d.E x i i).trace = d.multiplicity x := d.E_trace _ _ _

def proj : Sq (A × A) :=
  ∑ x, ∑ i, ∑ j, (d.multiplicity x)⁻¹ • outer (d.E x i j) (d.E x j i)ᴴ

theorem proj_apply (Z : Sq A) : act d.proj Z =
    ∑ x, ∑ i, ∑ j, ((d.multiplicity x)⁻¹ * (d.E x j i * Z).trace) • d.E x i j := by
  simp only [proj,sum_act,act_scaled,act_outer,conjTranspose_conjTranspose,smul_smul]

theorem proj_range (Z : Sq A) : act d.proj Z ∈ S := by
  rw [d.proj_apply]
  exact S.sum_mem fun x _ => S.sum_mem fun i _ => S.sum_mem fun j _ =>
    S.smul_mem (d.mem x i j) _

theorem trace_unit (Z : Sq A) (x i j) :
    (d.E x i j * act d.proj Z).trace = (d.E x i j * Z).trace := by
  simp only [d.proj_apply,Matrix.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,smul_eq_mul]
  rw [Fintype.sum_eq_single x]
  · rw [Fintype.sum_eq_single j]
    · rw [Fintype.sum_eq_single i]
      · rw [d.mul,d.mult_eq,mul_comm _ (d.multiplicity x),← mul_assoc,
          mul_inv_cancel₀ (d.mult_ne x),one_mul]
      · intro l hl
        rw [d.mul,d.E_trace_zero _ _ _ (Ne.symm hl),mul_zero]
    · intro k hk
      exact Finset.sum_eq_zero fun l _ => by
        rw [d.mul_other _ _ _ _ _ (Ne.symm hk),trace_zero,mul_zero]
  · intro y hy
    exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
      rw [d.off _ _ _ _ _ _ (Ne.symm hy),trace_zero,mul_zero]

theorem difference (Z : Sq A) {Y : Sq A} (h : Y ∈ S) :
    (Y * (Z - act d.proj Z)).trace = 0 := by
  have he (x i j) : (d.E x i j * (Z - act d.proj Z)).trace = 0 := by
    rw [Matrix.mul_sub,trace_sub,d.trace_unit,sub_self]
  rw [d.expand Y h]
  simp only [Matrix.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,he,smul_zero,Finset.sum_const_zero]

theorem projection_eq {P : Sq (A × A)} (h : TraceProjection S P) : P = d.proj := by
  apply super_ext
  intro Z
  have he := h.kills (Z - act d.proj Z) fun _ => d.difference Z
  rwa [act_sub,h.fixes _ (d.proj_range Z),sub_eq_zero] at he

include d in
theorem trace_faithful : TraceFaithful S := by
  intro Z hZ h
  have hu : act d.proj Z = 0 := by
    have hz (x i j) : (d.E x i j * Z).trace = 0 := (trace_mul_comm _ _).trans (h _ (d.mem x i j))
    simp only [d.proj_apply,hz,mul_zero,zero_smul,Finset.sum_const_zero]
  have hw (x i j) : act d.proj (d.E x i j) = d.E x i j := by
    simp only [d.proj_apply]
    rw [Fintype.sum_eq_single x]
    · rw [Fintype.sum_eq_single i]
      · rw [Fintype.sum_eq_single j]
        · rw [d.mul,d.mult_eq,inv_mul_cancel₀ (d.mult_ne x),one_smul]
        · intro l hl
          rw [d.mul,d.E_trace_zero _ _ _ hl,mul_zero,zero_smul]
      · intro k hk
        exact Finset.sum_eq_zero fun l _ => by
          rw [d.mul_other _ _ _ _ _ hk,trace_zero,mul_zero,zero_smul]
    · intro y hy
      exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
        rw [d.off _ _ _ _ _ _ hy,trace_zero,mul_zero,zero_smul]
  have he : act d.proj Z = Z := by
    conv_lhs => arg 2; rw [d.expand Z hZ]
    simp only [act_sum,act_smul,hw]
    exact (d.expand Z hZ).symm
  exact he.symm.trans hu

/-- A weighted sum of interchanges on the shared matrix factors. -/
def exchange (f : d.X → ℂ) : Sq (A × A) :=
  ∑ x, ∑ i, ∑ j, f x • (d.E x i j ⊗ₖ d.E x j i)

theorem realigned_eq : realigned d.proj = d.exchange (fun x => (d.multiplicity x)⁻¹) := by
  simp only [proj,exchange,realigned_sum,realigned_scale,realigned_outer,conjTranspose_conjTranspose]

end MatrixSystem
end Holant
