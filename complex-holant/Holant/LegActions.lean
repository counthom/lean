import Holant.RealignUnit

/-!
# Multiplication at a single slot

Place the two operators on slots (1,2) and (1,3), and multiply.
Testing slots two and three by independent matrices then returns
the product of the two first legs.
-/

open Matrix Module
open scoped Kronecker Pointwise
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement

variable {Γ Ω : Menu} {A B I : Type} {a : Bundle A} [Fintype A] [Fintype B]
  {k : Subfield ℂ} {H K : Submodule ℂ (Sq A)}

theorem Available.product (h : Available k Ω Γ a H) (g : Available k Ω Γ a K) :
    Available k Ω Γ a (H * K) :=
  ⟨h.family.mul g.family,op_product h.visible g.visible⟩

omit [Fintype A] in
theorem spread_action (X Y : Sq (A × B)) (Z : Sq B) :
    act (spread (X+Y)) Z = act (spread X) Z + act (spread Y) Z := by
  apply flat_injective
  rw [flat_act,flat_add,flat_act,flat_act,spread_add,add_mulVec]

omit [Fintype A] in
theorem spread_zero (Z : Sq B) :
    act (spread (0 : Sq (A × B))) Z = 0 := by
  apply flat_injective
  rw [flat_act,show spread (0 : Sq (A × B)) = 0 from rfl,zero_mulVec,flat_zero]

theorem spread_dual (X : Sq (A × A)) (Y Z : Sq A) :
    (act (spread X) Y * Z).trace = (act (spread (reversePair X)) Z * Y).trace := by
  induction X using Interaction.kron_induction with
  | zero =>
    rw [show reversePair (0 : Sq (A × A)) = 0 from rfl,spread_zero,spread_zero,
      Matrix.zero_mul,Matrix.zero_mul]
  | add X T hx ht =>
    rw [show reversePair (X+T) = reversePair X + reversePair T from rfl,
      spread_action,spread_action,Matrix.add_mul,Matrix.add_mul,trace_add,trace_add,hx,ht]
  | kron X T =>
    rw [reverse_kron,spread_kron,spread_kron,Matrix.smul_mul,Matrix.smul_mul,
      trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,mul_comm]

def nest (A : Type) := (Equiv.prodAssoc A A A).symm

def turn (A : Type) := ((Equiv.refl A).prodCongr (Equiv.prodComm A A)).trans (nest A)

omit [Fintype A] in
theorem perm_nest (a : Bundle A) : Bundle.Perm (a ⊙ₕ a ⊙ₕ a) ((a ⊙ₕ a) ⊙ₕ a) (nest A) :=
  .symm (.assoc _ _ _)

omit [Fintype A] in
theorem perm_turn (a : Bundle A) : Bundle.Perm (a ⊙ₕ a ⊙ₕ a) ((a ⊙ₕ a) ⊙ₕ a) (turn A) :=
  (.trans (.prod (.refl _) (.comm _ _)) (perm_nest a))

omit [Fintype A] in
theorem nest_kron (X Y Z : Sq A) :
    reindex (nest A) ((X ⊗ₖ Y) ⊗ₖ Z) = X ⊗ₖ (Y ⊗ₖ Z) := by
  ext ⟨i,j,k⟩ ⟨p,q,r⟩
  exact mul_assoc _ _ _

omit [Fintype A] in
theorem turn_kron (X Y Z : Sq A) :
    reindex (turn A) ((X ⊗ₖ Y) ⊗ₖ Z) = X ⊗ₖ (Z ⊗ₖ Y) := by
  ext ⟨i,j,k⟩ ⟨p,q,r⟩
  exact mul_right_comm (X i p) (Y k r) (Z j q) |>.trans (mul_assoc _ _ _)

variable [DecidableEq A]

def fork (X Y : Sq (A × A)) :=
  reindex (nest A) (X ⊗ₖ (1 : Sq A)) * reindex (turn A) (Y ⊗ₖ (1 : Sq A))

theorem fork_action (X Y : Sq (A × A)) (M N : Sq A) :
    act (spread (fork X Y)) (M ⊗ₖ N) = act (spread X) M * act (spread Y) N := by
  induction X using Interaction.kron_induction with
  | zero =>
    rw [fork,zero_kronecker,map_zero,Matrix.zero_mul,spread_zero,spread_zero,Matrix.zero_mul]
  | add X Z hx hz =>
    rw [fork,add_kronecker,map_add,Matrix.add_mul,spread_action,spread_action (A := A) X Z,
      Matrix.add_mul,← hx,← hz]
    rfl
  | kron X Z =>
    induction Y using Interaction.kron_induction with
    | zero =>
      rw [fork,zero_kronecker,map_zero,Matrix.mul_zero,spread_zero,spread_zero,Matrix.mul_zero]
    | add Y T hy ht =>
      rw [fork,add_kronecker,map_add,Matrix.mul_add,spread_action,spread_action Y T,
        Matrix.mul_add,← hy,← ht]
      rfl
    | kron Y T =>
      rw [fork,nest_kron,turn_kron,← mul_kronecker_mul,← mul_kronecker_mul,
        Matrix.mul_one,Matrix.one_mul,spread_kron,spread_kron,spread_kron,
        ← mul_kronecker_mul,trace_kronecker,Matrix.smul_mul,Matrix.mul_smul,smul_smul]

end Holant.Tower
