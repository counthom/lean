import Holant.Unweight

/-!
# Multiplicity spaces in an arbitrary representation

Split one idempotent in each simple summand. The matrix units then
identify all the other copies of its range, including their dual frames.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant
open Classical

variable {A : Type} [Fintype A] [DecidableEq A] {S : Subalgebra ℂ (Sq A)}

theorem split_idempotent {P : Sq A} (h : IsIdempotentElem P) :
    ∃ (J : Matrix A (Fin P.rank) ℂ) (L : Matrix (Fin P.rank) A ℂ), J * L = P ∧ L * J = 1 := by
  let f := Matrix.toLin' P
  let e : f.range ≃ₗ[ℂ] Fin P.rank → ℂ := (Module.finBasis ℂ f.range).equivFun
  let j := f.range.subtype.comp e.symm.toLinearMap
  let l := e.toLinearMap.comp f.rangeRestrict
  have hp := LinearMap.IsIdempotentElem.isProj_range f (h.map Matrix.toLinAlgEquiv')
  have hj : j.comp l = f := by
    apply LinearMap.ext
    intro x
    change (e.symm (e (f.rangeRestrict x))).val = f x
    rw [e.symm_apply_apply]
    rfl
  have hl : l.comp j = LinearMap.id := by
    apply LinearMap.ext
    intro x
    have hg : f.rangeRestrict (e.symm x).val = e.symm x :=
      Subtype.ext (hp.map_id _ (e.symm x).property)
    change e (f.rangeRestrict (e.symm x).val) = x
    rw [hg,e.apply_symm_apply]
  refine ⟨LinearMap.toMatrix' j,LinearMap.toMatrix' l,?_,?_⟩
  · rw [← LinearMap.toMatrix'_comp,hj,LinearMap.toMatrix'_toLin']
  · rw [← LinearMap.toMatrix'_comp,hl,LinearMap.toMatrix'_id]

namespace MatrixSystem

variable (d : MatrixSystem S)

def pivot (x : d.X) : d.D x := Classical.arbitrary _

abbrev parts : Unfold.Parts d.X where
  U := d.D
  W x := Fin (d.E x (d.pivot x) (d.pivot x)).rank
  neW x := by
    have hn := d.E_trace_ne x (d.pivot x)
    rw [trace_rank_idem (d.E_idem _ _)] at hn
    exact ⟨⟨0,Nat.pos_of_ne_zero fun h => hn (by rw [h,Nat.cast_zero])⟩⟩

theorem mult_card (x : d.X) : d.multiplicity x = (Fintype.card (d.parts.W x) : ℂ) := by
  rw [← d.mult_eq x (d.pivot x),trace_rank_idem (d.E_idem _ _)]
  simp [parts]

/-- Every factor has the same multiplicity throughout its sector. -/
theorem card_eq :
    Fintype.card A = ∑ x, Fintype.card (d.D x) * Fintype.card (d.parts.W x) := by
  have ht := congrArg Matrix.trace d.total
  simp only [trace_sum,d.central_eq,d.mult_eq,d.mult_card,trace_one,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at ht
  exact_mod_cast ht.symm

def J (x : d.X) : Matrix A (d.parts.W x) ℂ := (split_idempotent (d.E_idem x (d.pivot x))).choose
def L (x : d.X) : Matrix (d.parts.W x) A ℂ := (split_idempotent (d.E_idem x (d.pivot x))).choose_spec.choose

theorem JL (x) : d.J x * d.L x = d.E x (d.pivot x) (d.pivot x) :=
  (split_idempotent (d.E_idem x (d.pivot x))).choose_spec.choose_spec.1

theorem LJ (x) : d.L x * d.J x = 1 :=
  (split_idempotent (d.E_idem x (d.pivot x))).choose_spec.choose_spec.2

def slot (x) (i : d.D x) : Matrix A (d.parts.W x) ℂ := d.E x i (d.pivot x) * d.J x
def read (x) (i : d.D x) : Matrix (d.parts.W x) A ℂ := d.L x * d.E x (d.pivot x) i

theorem slot_read (x i j) : d.slot x i * d.read x j = d.E x i j := by
  unfold slot read
  rw [← Matrix.mul_assoc,Matrix.mul_assoc _ (d.J _),d.JL,d.mul,d.mul]

theorem read_slot (x i) : d.read x i * d.slot x i = 1 := by
  unfold slot read
  rw [← Matrix.mul_assoc,Matrix.mul_assoc (d.L x) (d.E _ _ _),d.mul]
  conv_lhs => arg 1; arg 2; rw [← d.JL]
  rw [
    ← Matrix.mul_assoc,d.LJ,Matrix.one_mul,d.LJ]

theorem read_other (x) (i j : d.D x) (h : i ≠ j) : d.read x i * d.slot x j = 0 := by
  unfold slot read
  rw [← Matrix.mul_assoc,Matrix.mul_assoc (d.L x) (d.E _ _ _),d.mul_other _ _ _ _ _ h,
    Matrix.mul_zero,Matrix.zero_mul]

theorem read_off (x y) (i : d.D x) (j : d.D y) (h : x ≠ y) : d.read x i * d.slot y j = 0 := by
  unfold slot read
  rw [← Matrix.mul_assoc,Matrix.mul_assoc (d.L x) (d.E _ _ _),d.off _ _ _ _ _ _ h,
    Matrix.mul_zero,Matrix.zero_mul]

end MatrixSystem
end Holant
