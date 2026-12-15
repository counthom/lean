import Holant.Coordinates

/-!
# The explicit orthogonal projection

The left top vectors are matrix units with a fixed weighted multiplicity
matrix. Their partners use the same matrix units on the second side.
The weights are not assumed normalized.
-/

open Matrix Filter Topology
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Holant
open Classical

variable {A B I : Type}

/-- Hilbert–Schmidt outer product between matrix spaces. -/
def outer (Y : Sq B) (X : Sq A) : Super A B :=
  vecMulVec (flat Y) (star (flat X))

theorem act_outer [Fintype A] (Y : Sq B) (X Z : Sq A) :
    act (outer Y X) Z = (Xᴴ * Z).trace • Y := by
  apply flat_injective
  rw [flat_act, flat_smul, outer, vecMulVec_mulVec, flat_inner]
  ext i
  exact mul_comm _ _

theorem mul_outer [Fintype B] {C : Type} (T : Super B C) (Y : Sq B) (X : Sq A) :
    T * outer Y X = outer (act T Y) X := by
  rw [outer, outer, mul_vecMulVec, flat_act]

theorem outer_mul [Fintype A] {C : Type} (T : Super C A) [Fintype C] (Y : Sq B) (X : Sq A) :
    outer Y X * T = outer Y (act Tᴴ X) := by
  rw [outer, outer, vecMulVec_mul, flat_act, star_mulVec, conjTranspose_conjTranspose]

theorem act_scaled [Fintype A] (z : ℂ) (T : Super A B) (X : Sq A) :
    act (z • T) X = z • act T X := by
  apply flat_injective
  rw [flat_act, flat_smul, flat_act, smul_mulVec]

variable [Fintype A] [Fintype B] [Fintype I] [DecidableEq A] [DecidableEq B]
  {F : I → Matrix B A ℂ} {P : Sq A} {Q : Sq B} {d : SectorAtoms F P Q}

namespace Coordinates
variable (c : Coordinates d)

def D (x) : Sq (c.U x) := diagonal (c.tau x)
def E (x) : Sq (c.V x) := diagonal (c.sigma x)
def v (x : d.X) (i j : d.S x) : Sq A := c.left x i * c.D x * (c.left x j)ᴴ
def w (x : d.X) (i j : d.S x) : Sq B := c.right x i * c.E x * (c.right x j)ᴴ
def z (x : d.X) : ℂ := ((c.D x)ᴴ * c.D x).trace

theorem D_pos (x) : (c.D x).PosDef := posDef_diagonal_iff.mpr (c.tau_pos x)
theorem E_pos (x) : (c.E x).PosDef := posDef_diagonal_iff.mpr (c.sigma_pos x)

theorem z_pos (x) : 0 < c.z x := by
  have h : c.D x ≠ 0 := (c.D_pos x).isUnit.ne_zero
  exact lt_of_le_of_ne (posSemidef_conjTranspose_mul_self _).trace_nonneg
    (Ne.symm (mt trace_conjTranspose_mul_self_eq_zero_iff.mp h))

theorem v_adj (x i j) : (c.v x i j)ᴴ = c.v x j i := by
  rw [v, v, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    (c.D_pos _).isHermitian.eq, Matrix.mul_assoc]

theorem w_adj (x i j) : (c.w x i j)ᴴ = c.w x j i := by
  rw [w, w, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    (c.E_pos _).isHermitian.eq, Matrix.mul_assoc]

theorem v_weight (x i j) :
    c.left x i * (c.left x j)ᴴ * P = c.alpha x j • c.v x i j := by
  have he := congrArg Matrix.conjTranspose (c.eigen_left x j)
  change (P * c.left x j)ᴴ = (c.alpha x j • (c.left x j * c.D x))ᴴ at he
  rw [conjTranspose_mul, d.balanced.left.isHermitian.eq, conjTranspose_smul,
    conj_of_pos (c.alpha_pos _ _), conjTranspose_mul, (c.D_pos _).isHermitian.eq] at he
  rw [Matrix.mul_assoc, he, Matrix.mul_smul, v, Matrix.mul_assoc]

theorem w_weight (x i j) :
    c.right x i * (c.right x j)ᴴ * Q = c.alpha x j • c.w x i j := by
  have he := congrArg Matrix.conjTranspose (c.eigen_right x j)
  change (Q * c.right x j)ᴴ = (c.alpha x j • (c.right x j * c.E x))ᴴ at he
  rw [conjTranspose_mul, d.balanced.right.isHermitian.eq, conjTranspose_smul,
    conj_of_pos (c.alpha_pos _ _), conjTranspose_mul, (c.E_pos _).isHermitian.eq] at he
  rw [Matrix.mul_assoc, he, Matrix.mul_smul, w, Matrix.mul_assoc]

theorem top_pair (x i j) :
    act (kraus F) (c.v x i j) = c.w x i j ∧ act (kraus F)ᴴ (c.w x i j) = c.v x i j := by
  have ⟨hl,hr⟩ := d.balanced.top_iff.mpr (c.units x i j)
  rw [c.v_weight,c.w_weight,act_smul] at hl
  rw [c.v_weight,c.w_weight,act_smul] at hr
  exact ⟨smul_right_injective _ (c.alpha_pos _ _).ne' hl,
    smul_right_injective _ (c.alpha_pos _ _).ne' hr⟩

theorem top_v (x i j) : act (gramOp F) (c.v x i j) = c.v x i j := by
  rw [gramOp, act_mul, (c.top_pair x i j).1, (c.top_pair x i j).2]

theorem v_norm (x i j) : ((c.v x i j)ᴴ * c.v x i j).trace = c.z x := by
  rw [c.v_adj, v, v, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (c.left x i)ᴴ, (c.frameL _ _).eq, Matrix.mul_one,
    Matrix.mul_assoc (c.left x j), trace_mul_cycle, (c.frameL _ _).eq, Matrix.one_mul,
    z, (c.D_pos _).isHermitian.eq]

theorem w_norm (x i j) : ((c.w x i j)ᴴ * c.w x i j).trace = c.z x := by
  rw [← (c.top_pair x i j).1, act_adjoint, (c.top_pair x i j).1,
    (c.top_pair x i j).2, c.v_norm]

theorem v_support (x i j) :
    d.p x i * c.v x i j = c.v x i j ∧ c.v x i j * d.p x j = c.v x i j := by
  rw [v, ← c.lproj, ← c.lproj]
  constructor
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (c.frameL _ _).left]
  · rw [Matrix.mul_assoc, (c.frameL _ _).right]

theorem coeff_corner (Z : Sq A) (x i j) :
    ((c.v x i j)ᴴ * (d.p x i * Z * d.p x j)).trace = ((c.v x i j)ᴴ * Z).trace := by
  rw [c.v_adj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (c.v_support x j i).2,
    trace_mul_cycle, (c.v_support x j i).1]

theorem fixed_corner {Z : Sq A} (hz : act (gramOp F) Z = Z) (x i j) :
    d.p x i * Z * d.p x j = (c.z x)⁻¹ • (((c.v x i j)ᴴ * Z).trace • c.v x i j) := by
  obtain ⟨X,Y,hp,hx⟩ := (d.balanced.fixed_iff Z).mp hz
  obtain ⟨r,hr⟩ := c.corner x i j ⟨_,hp⟩
  have he : d.p x i * Z * d.p x j = (r * c.alpha x j) • c.v x i j := by
    rw [hx, ← Matrix.mul_assoc, Matrix.mul_assoc _ P, (d.atom x j).comm,
      ← Matrix.mul_assoc, hr, Matrix.smul_mul, c.v_weight, smul_smul]
  rw [← c.coeff_corner Z x i j, he, Matrix.mul_smul, trace_smul, c.v_norm, smul_eq_mul,
    smul_smul, mul_comm _ (c.z x), inv_mul_cancel_left₀ (c.z_pos x).ne']

def top : Sq (A × A) :=
  ∑ x, ∑ i, ∑ j, (c.z x)⁻¹ • outer (c.v x i j) (c.v x i j)

theorem top_apply (Z : Sq A) : act c.top Z =
    ∑ x, ∑ i, ∑ j, (c.z x)⁻¹ • (((c.v x i j)ᴴ * Z).trace • c.v x i j) := by
  simp only [top, sum_act, act_scaled, act_outer]

theorem fixed_resolution {Z : Sq A} (hz : act (gramOp F) Z = Z) : act c.top Z = Z := by
  have hoff (x y) (i : d.S x) (j : d.S y) (hne : x ≠ y) :
      d.p x i * Z * d.p y j = 0 := by
    obtain ⟨X,Y,hp,hx⟩ := (d.balanced.fixed_iff Z).mp hz
    rw [hx, ← Matrix.mul_assoc, Matrix.mul_assoc _ P, (d.atom y j).comm,
      ← Matrix.mul_assoc, d.off x y hne _ _ ⟨_,hp⟩, Matrix.zero_mul]
  have hrow (x i) : d.p x i * Z = ∑ j, d.p x i * Z * d.p x j := by
    calc d.p x i * Z = d.p x i * Z * (∑ y, ∑ j, d.p y j) := by rw [d.total, Matrix.mul_one]
         _ = _ := by
           rw [Matrix.mul_sum, Fintype.sum_eq_single x]
           · rw [Matrix.mul_sum]
           · intro y hne
             rw [Matrix.mul_sum]
             exact Finset.sum_eq_zero fun j _ => hoff x y i j hne.symm
  rw [c.top_apply]
  simp only [← c.fixed_corner hz, ← hrow, ← Matrix.sum_mul, d.total, Matrix.one_mul]

theorem limit : Tendsto (fun n : ℕ => gramOp F ^ n) atTop (𝓝 c.top) ∧
    PowerPoint (gramOp F) c.top ∧ c.top.PosSemidef ∧ c.top * c.top = c.top := by
  obtain ⟨T,ht,hp,hs,hi,_⟩ := d.balanced.projection
  have fix (x i j) : act T (c.v x i j) = c.v x i j := by
    apply flat_injective
    rw [flat_act, ← fixed_iff_limit_fixed ht, ← flat_act, c.top_v]
  have he : T = c.top := by
    apply super_ext
    intro Z
    have hg : act (gramOp F) (act T Z) = act T Z := by
      rw [← act_mul, left_fixed_of_pow_tendsto ht]
    have hc (x i j) : ((c.v x i j)ᴴ * act T Z).trace = ((c.v x i j)ᴴ * Z).trace := by
      have hh := act_adjoint T (c.v x i j) Z
      rwa [fix, hs.isHermitian.eq, eq_comm] at hh
    calc act T Z = act c.top (act T Z) := (c.fixed_resolution hg).symm
         _ = act c.top Z := by simp only [c.top_apply, hc]
  rw [← he]
  exact ⟨ht,hp,hs,hi⟩

theorem top_transfer : kraus F * c.top =
    ∑ x, ∑ i, ∑ j, (c.z x)⁻¹ • outer (c.w x i j) (c.v x i j) := by
  simp only [top, Matrix.mul_sum, Matrix.mul_smul, mul_outer, (c.top_pair _ _ _).1]

/-- At the final step only the top part of L survives. -/
theorem recovery (he : gramOp F = c.top) : kraus F =
    ∑ x, ∑ i, ∑ j, (c.z x)⁻¹ • outer (c.w x i j) (c.v x i j) := by
  rw [← c.top_transfer, ← sub_eq_zero, ← conjTranspose_mul_self_eq_zero]
  have h0 : gramOp F * c.top = gramOp F := by rw [he, c.limit.2.2.2]
  have h1 : (kraus F)ᴴ * (kraus F - kraus F * c.top) = 0 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc]
    exact sub_eq_zero.mpr h0.symm
  rw [conjTranspose_sub, conjTranspose_mul, Matrix.sub_mul, Matrix.mul_assoc, h1,
    Matrix.mul_zero, sub_zero]

end Coordinates
end Holant
