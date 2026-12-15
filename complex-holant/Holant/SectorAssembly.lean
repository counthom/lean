import Holant.MarkedRank
import Holant.ReversedTest

/-!
# Reassembling the sectors inside the original wire

Each block occurs once. The assembled map is multiplicative and
trace preserving even when the matched support is proper.
-/

open Matrix Module
noncomputable section
namespace Holant.Tower
open Classical Reversed Residual

variable {A I B : Type} {V : I → Type} [Fintype A] [∀ t, Fintype (V t)]
  [∀ t, DecidableEq (V t)] {c : Cuts A V} {P : I → Sq A}

structure CutBasis (P : I → Sq A) (c : Cuts A V) : Prop where
  retract : ∀ t, c.R t * c.E t = 1
  proj : ∀ t, c.E t * c.R t = P t
  off : ∀ i j, i ≠ j → P i * P j = 0

def insertBlock (c : Cuts A V) (t : I) := rect (c.E t) (c.R t)

namespace CutBasis

variable (b : CutBasis P c)
include b

theorem unit (t : I) : insertBlock c t 1 = P t := by
  rw [insertBlock,rect_apply,Matrix.mul_one,b.proj]

theorem mul (t : I) (X Y : Sq (V t)) :
    insertBlock c t X * insertBlock c t Y = insertBlock c t (X*Y) := by
  simp only [insertBlock,rect_apply,Matrix.mul_assoc,← Matrix.mul_assoc (c.R t) (c.E t),
    b.retract,Matrix.one_mul]

theorem trace (t : I) (X : Sq (V t)) : (insertBlock c t X).trace = X.trace := by
  rw [insertBlock,rect_apply,trace_mul_comm,← Matrix.mul_assoc,b.retract,Matrix.one_mul]

theorem between {i j : I} (hne : i ≠ j) : c.R i * c.E j = 0 := by
  have he := congrArg (fun M => c.R i * M * c.E j) (b.off i j hne)
  rw [← b.proj,← b.proj] at he
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc (c.R i) (c.E i),b.retract,
    Matrix.one_mul,Matrix.mul_one,Matrix.mul_zero,Matrix.zero_mul] at he
  exact he

theorem other {i j : I} (hne : i ≠ j) (X : Sq (V i)) (Y : Sq (V j)) :
    insertBlock c i X * insertBlock c j Y = 0 := by
  simp only [insertBlock,rect_apply,Matrix.mul_assoc,← Matrix.mul_assoc (c.R i) (c.E j),
    b.between hne,Matrix.mul_zero,Matrix.zero_mul]

theorem block (t : I) (X : Sq A) :
    insertBlock c t (c.block X t) = P t * X * P t := by
  simp only [insertBlock,rect_apply,Cuts.block,← b.proj,Matrix.mul_assoc]

theorem reversed_product (F G : B → Sq A) (t : I) (p : B × B) :
    insertBlock c t (c.pairs F G p t) =
      P t * F p.1 * P t * (P t * G p.2 * P t) := by
  rw [Cuts.pairs,← b.mul,b.block,b.block]

theorem inverse {t : I} {M : Sq (V t)} [DecidableEq A] (h : IsUnit M) :
    IsUnit (1 - P t + insertBlock c t M) ∧
    (1 - P t + insertBlock c t M)⁻¹ * P t = insertBlock c t M⁻¹ := by
  let X := insertBlock c t M
  let Y := insertBlock c t M⁻¹
  have px : X * P t = X := by
    unfold X
    rw [← b.unit t,b.mul,Matrix.mul_one]
  have py : P t * Y = Y := by
    unfold Y
    rw [← b.unit t,b.mul,Matrix.one_mul]
  have yp : Y * P t = Y := by
    unfold Y
    rw [← b.unit t,b.mul,Matrix.mul_one]
  have pp : P t * P t = P t := by rw [← b.unit t,b.mul,Matrix.one_mul]
  have xy : X * Y = P t := by
    unfold X Y
    rw [b.mul,mul_nonsing_inv _ (M.isUnit_iff_isUnit_det.mp h),b.unit]
  have he : (1 - P t + X) * (1 - P t + Y) = 1 := by
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,
      Matrix.mul_one,px,py,pp,xy]
    abel
  refine ⟨(isUnit_iff_isUnit_det _).mpr (isUnit_det_of_right_inverse he),?_⟩
  change (1 - P t + X)⁻¹ * P t = Y
  rw [inv_eq_right_inv he,Matrix.add_mul,Matrix.sub_mul,Matrix.one_mul,pp,sub_self,zero_add,yp]

end CutBasis

variable [Fintype I]

def assemble (c : Cuts A V) : Blocks V →ₗ[ℂ] Sq A where
  toFun X := ∑ i, insertBlock c i (X i)
  map_add' X Y := by simp only [Pi.add_apply,map_add,Finset.sum_add_distrib]
  map_smul' z X := by simp only [Pi.smul_apply,map_smul,Finset.smul_sum,RingHom.id_apply]

namespace CutBasis
variable (b : CutBasis P c)
include b

theorem assemble_mul (X Y : Blocks V) :
    assemble c (X*Y) = assemble c X * assemble c Y := by
  change ∑ i, insertBlock c i (X i * Y i) = (∑ i, insertBlock c i (X i)) * ∑ i, insertBlock c i (Y i)
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum,Fintype.sum_eq_single i,b.mul]
  exact fun j hji => b.other hji.symm _ _

theorem assemble_trace (X : Blocks V) : (assemble c X).trace = ∑ i, (X i).trace := by
  change (∑ i, insertBlock c i (X i)).trace = _
  rw [trace_sum]
  exact Finset.sum_congr rfl fun i _ => b.trace i _

theorem assemble_one : assemble c 1 = ∑ i, P i :=
  Finset.sum_congr rfl fun i _ => b.unit i

theorem assemble_sector [DecidableEq I] (t : I) : assemble c (sector V t) = P t := by
  change (∑ i, insertBlock c i (sector V t i)) = P t
  rw [Fintype.sum_eq_single t]
  · simp [sector,b.unit]
  intro i hi
  simp [sector,hi]

end CutBasis
end Holant.Tower
