import Holant.Compress

/-!
# Squaring removes the exchange

Realignment intertwines changes of frame. On a shared factor tensored
with a multiplicity space the realigned square is especially simple.
Swapping the shared parts of the summation index twice restores them.
-/

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Holant
open Classical

variable {A B S U : Type}

theorem single_outer [DecidableEq A] (i j k l : A) (z : ℂ) :
    single (i,j) (k,l) z = outer (single i j z) (single k l 1) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [outer,flat,vecMulVec_apply,Pi.star_apply,single_apply,Prod.mk.injEq]
  split_ifs <;> simp_all

theorem restrict_realigned [Fintype A] [Fintype B] (E : Matrix A B ℂ) (T : Sq (A × A)) :
    restrictGate (E ⊗ₖ E) (realigned T) = realigned (restrictGate (sandwich E) T) := by
  have ha (M N : Sq (A × A)) : realigned (M + N) = realigned M + realigned N := rfl
  induction T using Matrix.induction_on' with
  | h_zero =>
    have hz : realigned (0 : Sq (A × A)) = 0 := rfl
    simp [hz,restrictGate]
    rfl
  | h_add M N hm hn =>
    simp only [restrictGate,ha,Matrix.mul_add,Matrix.add_mul] at hm hn ⊢
    rw [hm,hn]
    rfl
  | h_std_basis i g z =>
    obtain ⟨i,j⟩ := i
    obtain ⟨k,l⟩ := g
    rw [single_outer,restrictGate,restrictGate,mul_outer,outer_mul,realigned_outer,realigned_outer,
      sandwich_adj,act_sandwich,act_sandwich,conjTranspose_conjTranspose,
      conjTranspose_kronecker,← mul_kronecker_mul,← mul_kronecker_mul,
      conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc Eᴴ (single k l 1)ᴴ]

def lifted (S : Type) [DecidableEq S] (T : Sq (U × U)) :
    Sq ((S × U) × S × U) := Matrix.of (liftBlock S (U := U) (R := ℂ) T)

def flipShared : ((S × U) × S × U) ≃ ((S × U) × S × U) where
  toFun x := ((x.2.1,x.1.2),(x.1.1,x.2.2))
  invFun x := ((x.2.1,x.1.2),(x.1.1,x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem square_lifted (S : Type) [Fintype S] [DecidableEq S] [Fintype U] [DecidableEq U]
    (T : Sq (U × U)) : realigned (lifted S T) ^ 2 = exchanged S T ^ 2 := by
  rw [sq,sq]
  ext ⟨⟨a,i⟩,⟨b,j⟩⟩ ⟨⟨c,k⟩,⟨d,l⟩⟩
  rw [mul_apply,mul_apply]
  refine Fintype.sum_equiv flipShared _ _ ?_
  rintro ⟨⟨e,r⟩,⟨f,s⟩⟩
  simp only [flipShared,Equiv.coe_fn_mk,exchanged_apply,realigned_entry,lifted,of_apply,liftBlock]
  simp only [and_comm, eq_comm]

theorem act_entry [Fintype A] [DecidableEq A] (T : Super A B) (i j k l) :
    act T (single k l 1) i j = T (i,j) (k,l) := by
  simp [act, square, mulVec, dotProduct, Fintype.sum_prod_type, flat, single_apply,ite_and]

theorem restrict_sandwich [Fintype A] [Fintype B] (E : Matrix A B ℂ) (T : Sq (A × A)) (Z : Sq B) :
    act (restrictGate (sandwich E) T) Z = Eᴴ * act T (E * Z * Eᴴ) * E := by
  rw [restrictGate,act_mul,act_mul,sandwich_adj,act_sandwich,act_sandwich,conjTranspose_conjTranspose]

end Holant
