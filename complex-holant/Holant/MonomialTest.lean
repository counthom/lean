import Holant.UnitaryDensity
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# An intertwiner test for tensor words

A map intertwining all compact changes of basis also intertwines any
two matrices whose entries are given by a common function of the bag of
typed pairs. Apply polynomial density and then a linear functional on
the monomial basis.
-/
open Matrix MvPolynomial
open scoped Kronecker
noncomputable section
namespace Holant.Replica
open Classical

variable {A B : Type} {a : Bundle A} {b : Bundle B}

def tensor (M : ArrayM) : {A : Type} → Bundle A → Sq A
  | _, .empty => 1
  | _, @Bundle.atom I n _ _ _ => M ⟨I,n⟩
  | _, .pair a b => tensor M a ⊗ₖ tensor M b

def mon (s : Multiset Cell) : MvPolynomial Cell ℂ := monomial s.toFinsupp 1

theorem eval_mon (M : ArrayM) (i j : A) :
    eval (values M) (mon (bag a i j)) = tensor M a i j := by
  induction a with
  | empty => simp [bag,tensor,mon,monomial_zero',one_apply]
  | atom =>
    simp only [bag,tensor,mon,Multiset.toFinsupp_singleton]
    exact eval_X (f := values M) _
  | pair a b ha hb =>
    have hm (r s : Multiset Cell) : mon (r+s) = mon r * mon s := by
      simp only [mon,Multiset.toFinsupp_add,monomial_mul_monomial,one_mul]
    rw [bag,hm,map_mul,ha,hb]
    rfl

theorem apply_bag (f : Multiset Cell → ℂ) :
    ∃ L : MvPolynomial Cell ℂ →ₗ[ℂ] ℂ, ∀ s, L (mon s) = f s := by
  let B := basisMonomials Cell ℂ
  let L := B.constr ℂ (fun m => f (Multiset.toFinsupp.symm m))
  refine ⟨L,fun s => ?_⟩
  have he : mon s = B s.toFinsupp := by rw [show B = basisMonomials Cell ℂ from rfl,coe_basisMonomials]; rfl
  rw [he]
  simp [L]

variable [Fintype A] [Fintype B] {T : Matrix A B ℂ}

def Intertwines (a : Bundle A) (b : Bundle B) (T : Matrix A B ℂ) : Prop :=
  ∀ g : GroupU, tensor (matrices g) a * T = T * tensor (matrices g) b

theorem Intertwines.test (h : Intertwines a b T)
    {P : Sq A} {Q : Sq B} (f : Multiset Cell → ℂ)
    (hp : ∀ i j, f (bag a i j) = P i j)
    (hq : ∀ i j, f (bag b i j) = Q i j) :
    P * T = T * Q := by
  ext i j
  have he : ∑ l, T l j • mon (bag a i l) = ∑ r, T i r • mon (bag b r j) := by
    apply sub_eq_zero.mp
    apply unitary_density
    intro g
    simp only [map_sub,map_sum,MvPolynomial.smul_eq_C_mul,map_mul,eval_C,eval_mon]
    rw [sub_eq_zero]
    simpa only [mul_apply,mul_comm] using congrArg (fun M => M i j) (h g)
  obtain ⟨L,hl⟩ := apply_bag f
  simpa only [map_sum,map_smul,hl,hp,hq,smul_eq_mul,mul_comm,mul_apply] using congrArg L he

end Holant.Replica
