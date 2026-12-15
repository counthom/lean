import Holant.Top

/-!
# Undoing both positive sandwiches

The two square roots of the shared weight combine into the shared
pair amplitude. The entry formula retains both independent private
indices, including one-dimensional multiplicity spaces.
-/

open Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Holant
open Classical

variable {A B I J : Type}

def root (z : ℂ) : ℂ := ↑(Real.sqrt z.re)

theorem root_pos {z : ℂ} (h : 0 < z) : 0 < root z := by
  unfold root
  exact_mod_cast Real.sqrt_pos.mpr (Complex.pos_iff.mp h).1

@[simp] theorem star_root (z : ℂ) : star (root z) = root z := Complex.conj_ofReal _

theorem root_mul {z : ℂ} (h : 0 < z) : root z * root z = z := by
  unfold root
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Complex.pos_iff.mp h).1.le]
  exact Complex.ext rfl (Complex.pos_iff.mp h).2

theorem outer_scaled (X : Sq B) (Y : Sq A) (a b : ℂ) :
    outer (a • X) (b • Y) = (a * star b) • outer X Y := by
  ext i j
  simp only [outer, flat_smul, vecMulVec_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
    star_mul, Matrix.smul_apply]
  ring

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem sqrt_intertwine {M : Sq A} {N : Sq B} (hm : M.PosSemidef) (hn : N.PosSemidef)
    {G : Matrix B A ℂ} (h : N * G = G * M) : CFC.sqrt N * G = G * CFC.sqrt M := by
  rw [sqrt_eq_diag hm, sqrt_eq_diag hn]
  exact spectral_intertwine hm.1 hn.1 (fun t => ↑(Real.sqrt t)) h

omit [Fintype B] [DecidableEq B] in
theorem sqrt_scale {M : Sq A} (h : M.PosSemidef) {c : ℂ} (hc : 0 < c) :
    CFC.sqrt (c • M) = root c • CFC.sqrt M := by
  refine CFC.sqrt_unique ?_ ((CFC.sqrt_nonneg M).posSemidef.smul (root_pos hc).le).nonneg
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, root_mul hc, ← sq, CFC.sq_sqrt _ h.nonneg]

theorem sqrt_column {M : Sq A} {N : Sq B} (hm : M.PosSemidef) (hn : N.PosSemidef)
    {G : Matrix B A ℂ} {c : ℂ} (hc : 0 < c) (h : N * G = c • (G * M)) :
    CFC.sqrt N * G = root c • (G * CFC.sqrt M) := by
  rw [← Matrix.mul_smul] at h
  rw [sqrt_intertwine (hm.smul hc.le) hn h, sqrt_scale hm hc, Matrix.mul_smul]

theorem sqrt_block {M : Sq A} {N : Sq B} (hm : M.PosDef) (hn : N.PosDef)
    {G H : Matrix B A ℂ} {c e : ℂ} (hc : 0 < c) (he : 0 < e)
    (hg : N * G = c • (G * M)) (hh : N * H = e • (H * M)) :
    act (sandwich (CFC.sqrt N)) (G * M * Hᴴ) =
      (root c * root e) • (G * (M * M) * Hᴴ) := by
  have g := sqrt_column hm.posSemidef hn.posSemidef hc hg
  have h := congrArg Matrix.conjTranspose (sqrt_column hm.posSemidef hn.posSemidef he hh)
  rw [conjTranspose_mul, conjTranspose_smul, star_root, conjTranspose_mul,
    (pd_sqrt hm).isHermitian.eq] at h
  have hcomm : CFC.sqrt M * M = M * CFC.sqrt M := by
    conv_lhs => arg 2; rw [← pd_sqrt_mul_self hm]
    rw [← Matrix.mul_assoc, pd_sqrt_mul_self hm]
  rw [act_sandwich, ← Matrix.mul_assoc, ← Matrix.mul_assoc, g, Matrix.mul_assoc _ Hᴴ, h,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp only [Matrix.mul_assoc, hcomm,
    ← Matrix.mul_assoc (CFC.sqrt M) (CFC.sqrt M), pd_sqrt_mul_self hm]

variable [Fintype I] {F : I → Matrix B A ℂ} {P : Sq A} {Q : Sq B}
  {d : SectorAtoms F P Q}

namespace Coordinates
variable (c : Coordinates d)

def v₂ (x : d.X) (i j : d.S x) : Sq A :=
  c.left x i * (c.D x * c.D x) * (c.left x j)ᴴ

def w₂ (x : d.X) (i j : d.S x) : Sq B :=
  c.right x i * (c.E x * c.E x) * (c.right x j)ᴴ

theorem sandwich_term (x i j) :
    sandwich (CFC.sqrt Q) * outer (c.w x i j) (c.v x i j) * sandwich (CFC.sqrt P) =
    (c.alpha x i * c.alpha x j) • outer (c.w₂ x i j) (c.v₂ x i j) := by
  rw [mul_outer, outer_mul, sandwich_adj, (pd_sqrt d.balanced.left).isHermitian.eq, w, v,
    sqrt_block (c.E_pos _) d.balanced.right (c.alpha_pos _ _) (c.alpha_pos _ _)
      (c.eigen_right x i) (c.eigen_right x j),
    sqrt_block (c.D_pos _) d.balanced.left (c.alpha_pos _ _) (c.alpha_pos _ _)
      (c.eigen_left x i) (c.eigen_left x j),
    outer_scaled, star_mul, star_root, star_root, mul_comm (root (c.alpha x j)) (root (c.alpha x i)),
    mul_mul_mul_comm, root_mul (c.alpha_pos _ _), root_mul (c.alpha_pos _ _)]
  rfl

theorem unnormalized (he : gramOp F = c.top) :
    sandwich (CFC.sqrt Q) * kraus F * sandwich (CFC.sqrt P) =
    ∑ x, ∑ i, ∑ j, (c.z x)⁻¹ • ((c.alpha x i * c.alpha x j) •
      outer (c.w₂ x i j) (c.v₂ x i j)) := by
  rw [c.recovery he]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, c.sandwich_term]

end Coordinates
end Holant
