import Holant.Energy
import Holant.Spectral

/-!
# Top singular pairs form a weighted star algebra

A pair of normalized singular vectors is obtained by multiplying a
simultaneous intertwiner of the Kraus families on the right by P and Q.
No assertion of complete positivity of an inverse is required.
-/

open Matrix WithLp
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Holant
open Classical

variable {A B I : Type} [Fintype A] [Fintype B]
  {F : I → Matrix B A ℂ} {X X' P : Sq A} {Y Y' Q : Sq B}

/-- Intertwining in *both* directions. -/
structure Paired (F : I → Matrix B A ℂ) (X : Sq A) (Y : Sq B) : Prop where
  forward : ∀ i, F i * X = Y * F i
  backward : ∀ i, (F i)ᴴ * Y = X * (F i)ᴴ

namespace Paired

theorem flip (h : Paired F X Y) : Paired (adjFamily F) Y X :=
  ⟨h.backward, by simpa [adjFamily] using h.forward⟩

theorem zero : Paired F 0 0 := by constructor <;> simp
theorem one [DecidableEq A] [DecidableEq B] : Paired F 1 1 := by constructor <;> simp

theorem add (h : Paired F X Y) (k : Paired F X' Y') : Paired F (X+X') (Y+Y') := by
  constructor <;> simp only [Matrix.mul_add, Matrix.add_mul, h.forward, k.forward,
    h.backward, k.backward] <;> exact fun _ => trivial

theorem sub (h : Paired F X Y) (k : Paired F X' Y') : Paired F (X-X') (Y-Y') := by
  constructor <;> simp only [Matrix.mul_sub, Matrix.sub_mul, h.forward, k.forward,
    h.backward, k.backward] <;> exact fun _ => trivial

theorem smul (h : Paired F X Y) (c : ℂ) : Paired F (c • X) (c • Y) := by
  constructor
  · intro i; rw [Matrix.mul_smul, h.forward, Matrix.smul_mul]
  · intro i; rw [Matrix.mul_smul, h.backward, Matrix.smul_mul]

theorem mul (h : Paired F X Y) (k : Paired F X' Y') : Paired F (X*X') (Y*Y') := by
  constructor
  · intro i
    rw [← Matrix.mul_assoc, h.forward, Matrix.mul_assoc, k.forward, Matrix.mul_assoc]
  · intro i
    rw [← Matrix.mul_assoc, h.backward, Matrix.mul_assoc, k.backward, Matrix.mul_assoc]

theorem adj (h : Paired F X Y) : Paired F Xᴴ Yᴴ := by
  constructor
  · intro i
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose (h.backward i).symm
  · intro i
    simpa only [conjTranspose_mul] using congrArg Matrix.conjTranspose (h.forward i).symm

theorem sum {J : Type} (s : Finset J) {U : J → Sq A} {V : J → Sq B}
    (h : ∀ j ∈ s, Paired F (U j) (V j)) :
    Paired F (∑ j ∈ s, U j) (∑ j ∈ s, V j) := by
  constructor
  · intro i
    rw [Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun j hj => (h j hj).forward i
  · intro i
    rw [Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun j hj => (h j hj).backward i

variable [Fintype I]

theorem left (h : Paired F X Y) (Z : Sq A) :
    act (kraus F) (X * Z) = Y * act (kraus F) Z := by
  rw [act_kraus, act_kraus, Matrix.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← Matrix.mul_assoc, h.forward, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

theorem right (h : Paired F X Y) (Z : Sq A) :
    act (kraus F) (Z * X) = act (kraus F) Z * Y := by
  rw [act_kraus, act_kraus, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← h.backward, Matrix.mul_assoc, Matrix.mul_assoc]

theorem left_adjoint (h : Paired F X Y) (Z : Sq B) :
    act (kraus F)ᴴ (Y * Z) = X * act (kraus F)ᴴ Z := by
  rw [kraus_adj, h.flip.left]

theorem right_adjoint (h : Paired F X Y) (Z : Sq B) :
    act (kraus F)ᴴ (Z * Y) = act (kraus F)ᴴ Z * X := by
  rw [kraus_adj, h.flip.right]

end Paired

abbrev gramOp [Fintype I] (F : I → Matrix B A ℂ) : Sq (A × A) := (kraus F)ᴴ * kraus F

variable [Fintype I]

theorem gramOp_psd (F : I → Matrix B A ℂ) : (gramOp F).PosSemidef :=
  posSemidef_conjTranspose_mul_self _

theorem gramOp_star (F : I → Matrix B A ℂ) (Z : Sq A) :
    act (gramOp F) Zᴴ = (act (gramOp F) Z)ᴴ := by
  rw [gramOp, kraus_adj, kraus_comp, kraus_star]

omit [Fintype A] in
theorem gramOp_preserves (F : I → Matrix B A ℂ) :
    StarPreserving (R := ℂ) (U := A) star (gramOp F) := by
  rw [gramOp, kraus_adj, kraus_comp]
  exact kraus_preserves _

namespace Balanced
variable (h : Balanced F P Q)
include h

theorem top_iff :
    (act (kraus F) (X * P) = Y * Q ∧ act (kraus F)ᴴ (Y * Q) = X * P) ↔ Paired F X Y := by
  constructor
  · rintro ⟨e,g⟩
    rw [kraus_adj] at g
    have eq := le_antisymm (h.contraction e) (h.flip.contraction g)
    exact ⟨h.equality e eq.symm, h.flip.equality g eq⟩
  · intro k
    rw [k.left, k.left_adjoint, h.fwd, h.rev]
    exact ⟨rfl,rfl⟩

theorem unique (p : Paired F X Y) (q : Paired F X Y') : Y = Y' :=
  h.right.isUnit.mul_left_inj.mp ((h.top_iff.mpr p).1.symm.trans (h.top_iff.mpr q).1)

theorem normalize [DecidableEq A] [DecidableEq B] (p : Paired F X Y) :
    Paired F (P * X * P⁻¹) (Q * Y * Q⁻¹) := by
  have ⟨a,b⟩ := h.top_iff.mpr p.adj
  apply h.top_iff.mp
  rw [Matrix.mul_assoc (P * X), pd_inv_mul h.left, Matrix.mul_one,
    Matrix.mul_assoc (Q * Y), pd_inv_mul h.right, Matrix.mul_one]
  constructor
  · simpa only [← kraus_star, conjTranspose_mul, conjTranspose_conjTranspose,
      h.left.isHermitian.eq, h.right.isHermitian.eq] using congrArg Matrix.conjTranspose a
  · rw [kraus_adj] at b ⊢
    simpa only [← kraus_star, conjTranspose_mul, conjTranspose_conjTranspose,
      h.left.isHermitian.eq, h.right.isHermitian.eq] using congrArg Matrix.conjTranspose b

theorem fixed_iff (Z : Sq A) : act (gramOp F) Z = Z ↔
    ∃ (X : Sq A) (Y : Sq B), Paired F X Y ∧ Z = X * P := by
  rw [gramOp, act_mul]
  constructor
  · intro he
    refine ⟨Z * P⁻¹, act (kraus F) Z * Q⁻¹, h.top_iff.mp ?_, ?_⟩
    · rw [Matrix.mul_assoc, pd_inv_mul h.left, Matrix.mul_one, Matrix.mul_assoc, pd_inv_mul h.right,
        Matrix.mul_one, he]; exact ⟨rfl,rfl⟩
    · rw [Matrix.mul_assoc, pd_inv_mul h.left, Matrix.mul_one]
  · rintro ⟨X,Y,p,rfl⟩
    rw [p.left, h.fwd, p.left_adjoint, h.rev]

theorem bound {Z : Sq A} (hz : Z ≠ 0) {r : ℝ} (he : act (gramOp F) Z = (r : ℂ) • Z) :
    r ≤ 1 := by
  let X := Z * P⁻¹
  let Y := act (kraus F) Z * Q⁻¹
  have hx : X * P = Z := by rw [show X = _ from rfl, Matrix.mul_assoc, pd_inv_mul h.left, Matrix.mul_one]
  have hy : Y * Q = act (kraus F) Z := by
    unfold Y
    rw [Matrix.mul_assoc, pd_inv_mul h.right, Matrix.mul_one]
  have e : act (kraus F) (X * P) = Y * Q := by rw [hx, hy]
  have g : act (kraus (adjFamily F)) (Y * Q) = ((r : ℂ) • X) * P := by
    rw [← kraus_adj, hy, ← act_mul, Matrix.smul_mul, hx]; exact he
  have hx0 : X ≠ 0 := fun h0 => hz (by rw [← hx, h0, Matrix.zero_mul])
  have ht := (Complex.le_def.mp ((h.flip.contraction g).trans (h.contraction e))).1
  rw [energy_smul] at ht
  have ep := energy_pos h.left h.left hx0
  have hsq : r ^ 2 ≤ 1 := le_of_mul_le_mul_right (ht.trans_eq (one_mul _).symm) ep
  nlinarith

theorem eigen_le_one [DecidableEq A] (i : A × A) :
    (gramOp_psd F).1.eigenvalues i ≤ 1 := by
  let g := (gramOp_psd F).1
  let x := (g.eigenvectorBasis i).ofLp
  have hx : x ≠ 0 := (ofLp_eq_zero 2).ne.mpr (g.eigenvectorBasis.orthonormal.ne_zero i)
  apply h.bound (Z := square x) (by intro h0; exact hx (congrArg flat h0))
  apply flat_injective
  rw [flat_act, flat_square, flat_smul, flat_square]
  simpa only [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal, x, g] using g.mulVec_eigenvectorBasis i

theorem projection [DecidableEq A] :
    ∃ T : Sq (A × A), Filter.Tendsto (fun n : ℕ => gramOp F ^ n) Filter.atTop (nhds T) ∧
      PowerPoint (gramOp F) T ∧ T.PosSemidef ∧ T * T = T ∧
      ∀ Z, act T Z = Z ↔ ∃ (X : Sq A) (Y : Sq B), Paired F X Y ∧ Z = X * P := by
  obtain ⟨T,ht,hp,hs,hi,hf⟩ := power_limit (gramOp_psd F) h.eigen_le_one
  refine ⟨T,ht,hp,hs,hi,fun Z => ?_⟩
  rw [← h.fixed_iff, ← flat_injective.eq_iff (a := act T Z),
    ← flat_injective.eq_iff (a := act (gramOp F) Z), flat_act, flat_act, hf]

end Balanced
end Holant
