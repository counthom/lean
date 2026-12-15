import Holant.LegActions

/-!
# The range of the realigned unit is closed under products
-/

open Matrix Module
open scoped Kronecker Pointwise
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement

variable {Γ Ω : Menu} {A I : Type} {a : Bundle A} [Fintype A] [DecidableEq A] [Fintype I]
  {k : Subfield ℂ} {P : I → Sq A} {S : Subalgebra ℂ (Sq A)}
  {H : Submodule ℂ (Sq (A × A))} {L : Submodule ℂ (Sq (A × A × A))} {U : Super A A}

theorem ThreeLevels.fork (h : ThreeLevels k Ω Γ a S P H L)
    {X Y} (hx : X ∈ H) (hy : Y ∈ H) (i : I) :
    three P i * Tower.fork X Y * three P i ∈ L := by
  obtain ⟨K,g,p⟩ := h.two.available.kron h.one.available
  have v := (g.perm (perm_nest a)).product (g.perm (perm_turn a))
  apply h.top.crop h.top.sep h.top.shown h.top.over v
  · intro j
    have e := p _ (h.two.has j) _ (h.one.has j)
    rw [← h.top.sep.idem j]
    exact Submodule.mul_mem_mul ⟨_,e,nest_kron _ _ _⟩ ⟨_,e,turn_kron _ _ _⟩
  exact Submodule.mul_mem_mul ⟨_,p _ hx _ S.one_mem,rfl⟩ ⟨_,p _ hy _ S.one_mem,rfl⟩

namespace LegUnit

variable (u : LegUnit k Γ a H U) (h : ThreeLevels k Ω Γ a S P H L)
include u h

theorem diagonal : InBlocks (through P) (through P) U :=
  (InBlocks.spread_iff (realigned U)).mp (h.two.blocks' u.cell)

theorem corner (X : Sq A) (i : I) : act U (P i * X * P i) = P i * act U X * P i := by
  have he := congrArg (fun T => act T X) ((u.diagonal h).inter h.one.sep.through h.one.sep.through i)
  simp only [act_mul,through,act_kron,transpose_transpose] at he
  exact he.symm

theorem in_blocks {X} (hx : act U X = X) : InBlocks P P X :=
  hx ▸ (u.diagonal h).apply h.one.sep X

theorem comm {X} (hx : act U X = X) (i : I) : P i * X = X * P i :=
  (u.in_blocks h hx).inter h.one.sep h.one.sep i

theorem crop_product {X Y} (hx : act U X = X) (hy : act U Y = Y) (i : I) :
    act U (P i * (X*Y) * P i) = P i * (X*Y) * P i := by
  have he := u.top_leg h (h.fork u.cell u.cell i) (X ⊗ₖ Y)
  have hc : three P i = both P (both P P) i := rfl
  have e : P i * ((P i * X * P i) * (P i * Y * P i)) * P i =
      P i * (X*Y) * P i := by
    have e1 : P i * X * P i = P i * X := by
      rw [Matrix.mul_assoc,← u.comm h hx,← Matrix.mul_assoc,h.one.sep.idem]
    have e2 (T : Sq A) : T * P i * P i = T * P i := by
      rw [Matrix.mul_assoc,h.one.sep.idem]
    simp only [← Matrix.mul_assoc,h.one.sep.idem,e1,e2]
  have g : act (spread (three P i * fork (realigned U) (realigned U) * three P i))
      (X ⊗ₖ Y) = P i * (X*Y) * P i := by
    rw [hc,spread_corner,act_mul,act_mul,through,act_kron,transpose_transpose,through,act_kron,transpose_transpose,both,
      ← mul_kronecker_mul,← mul_kronecker_mul,fork_action,
      show spread (realigned U) = U from rfl,u.corner h,u.corner h,hx,hy,
      e]
  rw [g] at he
  exact he

theorem product {X Y} (hx : act U X = X) (hy : act U Y = Y) :
    act U (X*Y) = X*Y := by
  have hh : ∑ i, P i * (X*Y) * P i = X*Y :=
    (u.in_blocks h hx).mul (u.in_blocks h hy) h.one.sep h.one.sep
  rw [← hh,act_sum]
  exact Finset.sum_congr rfl fun i _ => u.crop_product h hx hy i

theorem lower {X} (hx : X ∈ S) : act U X = X := by
  have he (i : I) : act U (P i * X) = P i * X := by
    have hh := u.leg (h.tensor i hx S.one_mem) (P i)
    rw [Matrix.mul_one,spread_kron,h.one.sep.idem,act_smul] at hh
    exact smul_right_injective _ (h.axis.traces i) hh
  have hs : ∑ i, P i * X = X := by rw [← Matrix.sum_mul,h.axis.total,Matrix.one_mul]
  rw [← hs,act_sum]
  exact Finset.sum_congr rfl fun i _ => he i

end LegUnit
end Holant.Tower
