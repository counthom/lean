import Holant.Semisimple

/-!
# Matrix units in the given representation

No compatibility between conjugate transpose and the algebra is required.
The block coefficients, multiplication table and central idempotents are
transported from the finite product of full matrix algebras.
-/

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Holant
open Classical

variable {A : Type} [Fintype A] [DecidableEq A] {S : Subalgebra ℂ (Sq A)}

structure MatrixSystem (S : Subalgebra ℂ (Sq A)) where
  X : Type
  D : X → Type
  [fin : Fintype X]
  [finD : ∀ x, Fintype (D x)]
  [decD : ∀ x, DecidableEq (D x)]
  [ne : ∀ x, Nonempty (D x)]
  alg : S ≃ₐ[ℂ] ∀ x, Sq (D x)

attribute [instance] MatrixSystem.fin MatrixSystem.finD MatrixSystem.decD MatrixSystem.ne

theorem TraceFaithful.system (h : TraceFaithful S) : Nonempty (MatrixSystem S) := by
  obtain ⟨n,d,hn,⟨g⟩⟩ := h.blocks
  exact ⟨{ X := Fin n, D := fun i => Fin (d i), alg := g }⟩

namespace MatrixSystem
variable (d : MatrixSystem S)

def into : (∀ x, Sq (d.D x)) →ₐ[ℂ] Sq A := S.val.comp d.alg.symm.toAlgHom

theorem inj : Function.Injective d.into := fun _ _ h => d.alg.symm.injective (Subtype.ext h)

def E (x) (i j : d.D x) : Sq A := d.into (Pi.single x (Matrix.single i j 1))
def central (x : d.X) : Sq A := d.into (Pi.single x 1)

theorem mem (x i j) : d.E x i j ∈ S := (d.alg.symm _).property
theorem central_mem (x) : d.central x ∈ S := (d.alg.symm _).property

theorem E_ne (x i j) : d.E x i j ≠ 0 := by
  intro h
  unfold E at h
  have ht := d.inj (h.trans (map_zero d.into).symm)
  have he := congrArg (fun M => M x i j) ht
  simp at he

theorem mul (x i j l) : d.E x i j * d.E x j l = d.E x i l := by
  simp only [E,← map_mul]
  congr 1
  funext y
  by_cases h : y = x
  · subst y
    simp [single_mul_single_same]
  · simp [Pi.single_eq_of_ne h]

theorem mul_other (x i j k l) (h : j ≠ k) : d.E x i j * d.E x k l = 0 := by
  unfold E
  rw [← map_mul,← map_zero d.into]
  congr 1
  funext y
  by_cases g : y = x
  · subst y
    simp [single_mul_single_of_ne _ _ _ _ h]
  · simp [Pi.single_eq_of_ne g]

theorem off (x y) (i j : d.D x) (k l : d.D y) (h : x ≠ y) : d.E x i j * d.E y k l = 0 := by
  unfold E
  rw [← map_mul,← map_zero d.into]
  congr 1
  funext z
  by_cases hz : z = x
  · subst z; simp [Pi.single_eq_of_ne h]
  · simp [Pi.single_eq_of_ne hz]

theorem E_idem (x i) : IsIdempotentElem (d.E x i i) := d.mul _ _ _ _

theorem E_trace_ne (x i) : (d.E x i i).trace ≠ 0 :=
  fun h => d.E_ne _ _ _ (Residual.idempotent_eq_zero_of_trace_eq_zero (d.E_idem _ _) h)

theorem E_trace (x i j) : (d.E x i i).trace = (d.E x j j).trace := by
  rw [← d.mul x i j i,trace_mul_comm,d.mul]

theorem E_trace_zero (x i j) (h : i ≠ j) : (d.E x i j).trace = 0 := by
  rw [← d.mul x i i j,trace_mul_comm,d.mul_other _ _ _ _ _ h.symm,trace_zero]

theorem central_eq (x) : d.central x = ∑ i, d.E x i i := by
  unfold central E
  rw [← map_sum]
  congr 1
  funext y
  by_cases h : y = x
  · subst y
    simp [sum_single_one]
  · simp [Pi.single_eq_of_ne h]

theorem central_left (x i j) : d.central x * d.E x i j = d.E x i j := by
  rw [central_eq,Matrix.sum_mul,Fintype.sum_eq_single i,d.mul]
  exact fun k hk => d.mul_other _ _ _ _ _ hk

theorem central_right (x i j) : d.E x i j * d.central x = d.E x i j := by
  rw [central_eq,Matrix.mul_sum,Fintype.sum_eq_single j,d.mul]
  exact fun k hk => d.mul_other _ _ _ _ _ hk.symm

theorem central_ne (x) : d.central x ≠ 0 := by
  intro h
  let i := Classical.arbitrary (d.D x)
  exact d.E_ne x i i (by simpa only [h,Matrix.zero_mul] using (d.central_left x i i).symm)

theorem central_mul (x y) :
    d.central x * d.central y = if x = y then d.central x else 0 := by
  split
  · subst y
    conv_lhs => arg 2; rw [central_eq]
    rw [Matrix.mul_sum]
    simp only [central_left]
    exact (d.central_eq _).symm
  · rename_i h
    rw [central_eq,central_eq,Matrix.sum_mul]
    exact Finset.sum_eq_zero fun i _ => by
      rw [Matrix.mul_sum]
      exact Finset.sum_eq_zero fun j _ => d.off _ _ _ _ _ _ h

theorem total : ∑ x, d.central x = 1 := by
  unfold central
  rw [← map_sum,← map_one d.into]
  congr 1
  funext y
  rw [Finset.sum_apply,Fintype.sum_eq_single y,Pi.single_eq_same]
  · rfl
  · intro x hx
    exact Pi.single_eq_of_ne hx.symm _

def sectors : Sectors A d.X :=
  ⟨d.central,d.central_ne,d.central_mul,by rw [d.total]; ext; simp [one_apply]⟩

theorem nonempty [Nonempty A] : Nonempty d.X := by
  by_contra! h
  have e := d.total
  rw [Fintype.sum_empty] at e
  exact zero_ne_one e

theorem expand (M : Sq A) (h : M ∈ S) :
    M = ∑ x, ∑ i, ∑ j, d.alg ⟨M,h⟩ x i j • d.E x i j := by
  let R := d.alg ⟨M,h⟩
  have he : M = d.into R := by
    change M = (d.alg.symm (d.alg _)).val
    rw [d.alg.symm_apply_apply]
  refine he.trans ?_
  simp only [E,← map_smul,← map_sum]
  congr 1
  funext x
  rw [Finset.sum_apply,Fintype.sum_eq_single x]
  · simp only [Finset.sum_apply,Pi.smul_apply,Pi.single_eq_same,smul_single,smul_eq_mul,mul_one]
    exact Matrix.matrix_eq_sum_single _
  · intro y hy
    simp [Pi.single_eq_of_ne hy.symm]

end MatrixSystem
end Holant
