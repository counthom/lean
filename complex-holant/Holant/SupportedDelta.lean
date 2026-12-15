import Holant.Encode

/-!
# One exponent for all compressions of a fixed bundle

Invertibility on a matched image is expressed by adding the identity
on the complementary kernel. The encodings may be oblique. Positivity
is never assumed in the necessary identity.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant
open Classical Replica

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

namespace Interaction

def cut (P : Sq A) (M : Sq (A × A)) := (P ⊗ₖ P)*M*(P ⊗ₖ P)

def complete (P : Sq A) (M : Sq (A × A)) := cut P M + (1 - (P ⊗ₖ P))

def passes (n : ℕ) (P : Sq A) (M : Sq (A × A)) :=
  IsUnit (complete P M) → delta ((cut P M)^n) = 0

variable {E : Matrix A B ℂ} {F : Matrix B A ℂ}

theorem extend_mul (h : F*E = 1) (X : Sq B) :
    (E*X*F + (1 - E*F))*E = E*X := by
  rw [Matrix.add_mul,Matrix.sub_mul,Matrix.one_mul, Matrix.mul_assoc _ F E,
    Matrix.mul_assoc _ F E,h,Matrix.mul_one,Matrix.mul_one,sub_self,add_zero]

theorem unit_extend (h : F*E = 1) {X : Sq B} :
    IsUnit (E*X*F + (1 - E*F)) ↔ IsUnit X := by
  let G := E*X*F + (1 - E*F)
  constructor
  · intro hu
    have hg : (F*G⁻¹*E)*X = 1 := by
      rw [Matrix.mul_assoc,← extend_mul h,← Matrix.mul_assoc,Matrix.mul_assoc F]
      change F * (G⁻¹*G) * E = 1
      rw [nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hu),Matrix.mul_one,h]
    exact (isUnit_iff_isUnit_det _).mpr (isUnit_det_of_left_inverse hg)
  intro hu
  have hh : G * (1-E*F) = 1-E*F := by
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,show G*E = E*X from extend_mul h X]
    exact add_sub_cancel_left _ _
  have hi : G * (E*X⁻¹*F + (1-E*F)) = 1 := by
    rw [Matrix.mul_add,hh,← Matrix.mul_assoc,← Matrix.mul_assoc,show G*E = E*X from extend_mul h X,
      Matrix.mul_assoc E,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu),Matrix.mul_one]
    exact add_sub_cancel _ _
  exact (isUnit_iff_isUnit_det _).mpr (isUnit_det_of_right_inverse hi)

omit [DecidableEq A] [DecidableEq B] in
theorem cut_eq (E : Matrix A B ℂ) (F : Matrix B A ℂ) (M : Sq (A × A)) :
    cut (E*F) M = (E ⊗ₖ E)*((F ⊗ₖ F)*M*(E ⊗ₖ E))*(F ⊗ₖ F) := by
  rw [cut,mul_kronecker_mul]
  simp only [Matrix.mul_assoc]

theorem passes_iff (h : F*E = 1) (M : Sq (A × A)) {n : ℕ} (hn : 0 < n) :
    passes n (E*F) M ↔
      (IsUnit ((F ⊗ₖ F)*M*(E ⊗ₖ E)) → delta (((F ⊗ₖ F)*M*(E ⊗ₖ E))^n) = 0) := by
  have ht : (F ⊗ₖ F)*(E ⊗ₖ E) = 1 := by rw [← mul_kronecker_mul,h,one_kronecker_one]
  rw [passes,complete,cut_eq,delta_retract h h _ hn,mul_kronecker_mul,unit_extend ht]

end Interaction

open Interaction

variable {k : Subfield ℂ} [IsAlgClosed k] [ConjField k] {Γ : Menu}

theorem NoQ.uniform_size (hq : NoQ k Γ) (hg : Γ.over k) (a : Bundle A)
    (B : Type) [Fintype B] [DecidableEq B] :
    ∃ m : ℕ, 0 < m ∧ ∀ n, 0 < n → m ∣ n →
      ∀ J : Matrix A B ℂ, ∀ L : Matrix B A ℂ,
        ConeMap k Γ a a (J*L) → L*J = 1 → ∀ M,
        ConeMap k Γ (a ⊙ₕ a) (a ⊙ₕ a) M → passes n (J*L) M := by
  cases isEmpty_or_nonempty B with
  | inl he =>
    refine ⟨1,by decide,fun n hn _ J L _ h M _ => ?_⟩
    rw [passes_iff h M hn]
    intro _
    apply Interaction.zero
    exact ⟨0,0,fun i => isEmptyElim i⟩
  | inr he =>
    obtain ⟨t,ht⟩ := finite_charts (B := B) hg a
    choose m hm hd using fun f : Chart k Γ a B =>
      (hq.later f.e.reach).uniform_delta f.e.over f.b f.b
    refine ⟨∏ f ∈ t, m f,Finset.prod_pos fun i _ => hm i,?_⟩
    intro n hn hv J L hp hl M hM
    obtain ⟨f,hf,hu⟩ := ht J L hp hl
    obtain ⟨E,F,h₁,h₂,hE,hF⟩ := f.encode hp hl hu
    rw [← h₂,passes_iff h₁ M hn]
    obtain ⟨r,rfl⟩ := dvd_trans (Finset.dvd_prod_of_mem m hf) hv
    exact hd f r _ (((hF.kron hF).mul (hM.keep f.e)).mul (hE.kron hE))

theorem NoQ.uniform_supported (hq : NoQ k Γ) (hg : Γ.over k) (a : Bundle A) :
    ∃ m : ℕ, 0 < m ∧ ∀ n, 0 < n → m ∣ n →
      ∀ P, ConeMap k Γ a a P → IsIdempotentElem P → ∀ M,
        ConeMap k Γ (a ⊙ₕ a) (a ⊙ₕ a) M → passes n P M := by
  choose m hm hd using fun r : Fin (Fintype.card A + 1) => hq.uniform_size hg a (Fin r.val)
  refine ⟨∏ r, m r,Finset.prod_pos fun i _ => hm i,?_⟩
  intro n hn hv P hp he M hM
  let r : Fin (Fintype.card A + 1) := ⟨P.rank, Nat.lt_succ_of_le (rank_le_card_width P)⟩
  obtain ⟨J,L,hj,hl⟩ := split_projection he
  have hh : ConeMap k Γ a a (J*L) := by rw [hj]; exact hp
  have ht := hd r n hn (dvd_trans (Finset.dvd_prod_of_mem m (Finset.mem_univ _)) hv)
    J L hh hl M hM
  rw [hj] at ht
  exact ht

end Holant
