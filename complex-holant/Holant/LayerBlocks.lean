import Holant.LayerWiring

/-!
# Matched blocks under arbitrary cuts of the spectator bundle
-/

open Matrix Module
open scoped Kronecker
noncomputable section
namespace Holant.Tower
open Classical Replica Measurement

variable {Γ Ω : Menu} {A B C I : Type} {a : Bundle A} {b : Bundle B} {c : Bundle C}
  {k : Subfield ℂ} {H : Submodule ℂ (Sq A)}
  {P : I → Sq A} {Q : I → Sq B} {R : I → Sq C}

def both (P : I → Sq A) (Q : I → Sq B) (i : I) := P i ⊗ₖ Q i
def through (P : I → Sq A) (i : I) := P i ⊗ₖ (P i)ᵀ

variable [Fintype A] [Fintype B] [Fintype C]

theorem Separated.idem (s : Separated P) (i : I) : P i * P i = P i := by
  rw [s,ite_eq_left rfl]

theorem Separated.both (s : Separated P) (u : Separated Q) : Separated (both P Q) := by
  intro i j
  rw [Tower.both,Tower.both,← mul_kronecker_mul,s,u]
  split <;> simp

theorem Separated.through (s : Separated P) : Separated (through P) := by
  intro i j
  rw [Tower.through,Tower.through,← mul_kronecker_mul,← transpose_mul,s,s]
  by_cases h : i = j
  · subst j; simp
  simp [h,Ne.symm h]

omit [Fintype A] in
theorem spread_kron (X : Sq A) (Y Z : Sq B) :
    act (spread (X ⊗ₖ Y)) Z = (Y * Z).trace • X := by
  rw [trace_mul_comm]
  ext i j
  simp only [act,square,mulVec,dotProduct,flat,Fintype.sum_prod_type,spread,
    of_apply,kroneckerMap_apply,trace,diag_apply,mul_apply,Matrix.smul_apply,
    smul_eq_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype A] [Fintype B] in
theorem spread_add (X Y : Sq (A × B)) : spread (X + Y) = spread X + spread Y := rfl

omit [Fintype A] [Fintype B] in
theorem spread_sum (f : I → Sq (A × B)) (s : Finset I) :
    spread (∑ i ∈ s, f i) = ∑ i ∈ s, spread (f i) := by
  ext; simp [spread,Matrix.sum_apply]

theorem spread_corner (X : Sq (A × B)) (t : I) :
    spread (both P Q t * X * both P Q t) = through P t * spread X * through Q t := by
  induction X using Interaction.kron_induction with
  | zero =>
    have h : spread (0 : Sq (A × B)) = 0 := rfl
    simp [h]
  | add X Y hx hy =>
    rw [Matrix.mul_add,Matrix.add_mul,spread_add,hx,hy,spread_add,Matrix.mul_add,
      Matrix.add_mul]
  | kron X Y =>
    apply super_ext
    intro Z
    rw [both,← mul_kronecker_mul,← mul_kronecker_mul,spread_kron,
      act_mul,act_mul,through,through,act_kron,transpose_transpose,spread_kron,act_kron,
      transpose_transpose,Matrix.mul_smul,Matrix.smul_mul]
    rw [← Matrix.mul_assoc Y,trace_mul_comm (Y * _) (Q t)]
    simp only [Matrix.mul_assoc]

omit [Fintype A] in
theorem splice_kron (X : Sq A) (Y Z : Sq B) (T : Sq C) :
    splice (X ⊗ₖ Y) (Z ⊗ₖ T) = (Y*Z).trace • (X ⊗ₖ T) := by
  apply_fun spread using (Function.LeftInverse.injective (f := spread) (g := pack)
    (fun _ => rfl))
  rw [spread_splice]
  change spread _ * spread _ = (Y*Z).trace • spread (X ⊗ₖ T)
  apply super_ext
  intro M
  rw [act_mul,spread_kron Z T M,act_smul,spread_kron]
  apply flat_injective
  simp only [flat_smul,flat_act,smul_mulVec]
  have h := congrArg flat (spread_kron X T M)
  rw [flat_act,flat_smul] at h
  rw [h,smul_comm]

variable [Fintype I]

def InBlocks (P : I → Sq A) (Q : I → Sq B) (X : Matrix A B ℂ) : Prop :=
  ∑ i, P i * X * Q i = X

theorem Marked.blocks (h : Marked k Γ a P H) (s : Separated P) {X : Sq A} (hx : X ∈ H) :
    InBlocks P P X := by
  have he (i : I) : P i * X * P i = P i * X := by
    rw [Matrix.mul_assoc,← h.comm i X hx,← Matrix.mul_assoc,s.idem]
  unfold InBlocks
  simp_rw [he]
  rw [← Matrix.sum_mul,h.left _ hx]

theorem InBlocks.spread_iff (X : Sq (A × B)) :
    InBlocks (both P Q) (both P Q) X ↔ InBlocks (through P) (through Q) (spread X) := by
  unfold InBlocks
  rw [← (Function.LeftInverse.injective (f := spread) (g := pack) (fun _ => rfl)).eq_iff,
    spread_sum]
  simp_rw [spread_corner]

variable {X : Matrix A B ℂ}

theorem InBlocks.left (h : InBlocks P Q X) (p : Separated P) :
    (∑ i, P i) * X = X := by
  conv_lhs => rhs; rw [← show ∑ i, P i * X * Q i = X from h]
  simp only [Matrix.mul_sum,← Matrix.mul_assoc,p.sum_left]
  exact h

theorem InBlocks.inter (h : InBlocks P Q X) (p : Separated P) (q : Separated Q) (i : I) :
    P i * X = X * Q i := by
  have e := show ∑ i, P i * X * Q i = X from h
  conv_lhs => rhs; rw [← e]
  conv_rhs => lhs; rw [← e]
  rw [Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (P j * X),p,q]
  by_cases g : i = j
  · subst j; simp
  simp [g,Ne.symm g]

theorem InBlocks.mul {Y : Matrix B C ℂ} (h : InBlocks P Q X) (g : InBlocks Q R Y)
    (p : Separated P) (q : Separated Q) : InBlocks P R (X * Y) := by
  unfold InBlocks
  simp_rw [← Matrix.mul_assoc,h.inter p q]
  simp_rw [Matrix.mul_assoc]
  rw [← Matrix.mul_sum]
  have e := show ∑ i, Q i * Y * R i = Y from g
  simp_rw [Matrix.mul_assoc] at e
  rw [e]

structure Room (k : Subfield ℂ) (Ω Γ : Menu) (a : Bundle A)
    (P : I → Sq A) (H : Submodule ℂ (Sq A)) : Prop extends TopLayer k Ω Γ a P H where
  sep : Separated P
  shown : Shown k Γ a P
  over : Γ.over k

theorem Room.accept (h : Room k Ω Γ a P H) {K} (g : Available k Ω Γ a K)
    (hp : ∀ i, P i ∈ K) {X} (hx : X ∈ K) (hb : InBlocks P P X) : X ∈ H := by
  rw [← show ∑ i, P i * X * P i = X from hb]
  exact H.sum_mem fun i _ => h.crop h.sep h.shown h.over g hp i X hx

theorem Room.blocks' (h : Room k Ω Γ a P H) {X} (hx : X ∈ H) : InBlocks P P X :=
  h.blocks h.sep hx

end Holant.Tower
