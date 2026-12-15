import Holant.CentralFront

/-! # Separating orthogonal pieces by one faithful reading -/

open Matrix
noncomputable section
namespace Holant
open Classical

variable {A U D I : Type} [Fintype A] [Fintype U] [Fintype D]
  {E : Matrix A U ℂ} {M : Sq A}

theorem extend_restrict (E : Matrix A U ℂ) (M : Sq A) :
    extendBy E (restrictGate E M) = (E*Eᴴ) * M * (E*Eᴴ) := by
  simp only [extendBy,restrictGate,Matrix.mul_assoc]

theorem Frame.repeats (e : Frame E) {N : Sq U} (h : M = extendBy E N) :
    E*Eᴴ*M = M ∧ M*(E*Eᴴ) = M := by
  rw [h,extendBy]
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc Eᴴ E,e.eq,Matrix.one_mul,and_self]

theorem SupportProjection.inside {T : Sq A} (h : SupportProjection M T)
    (e : Frame E) {N : Sq U} (g : M = extendBy E N) : E*Eᴴ*T = T := by
  obtain ⟨J,hj⟩ := h.factors
  rw [← hj,← Matrix.mul_assoc,(e.repeats g).1]

namespace Pieces

variable [Fintype I] {P : I → Sq A} (p : Pieces P) (h : SupportProjection M (∑ i, P i))

include p

theorem sum_left (i : I) : (∑ j, P j) * P i = P i := by
  rw [Matrix.sum_mul,Fintype.sum_eq_single i,(p.proj i).idem]
  exact fun j g => p.off j i g

theorem sum_right (i : I) : P i * (∑ j, P j) = P i := by
  rw [Matrix.mul_sum,Fintype.sum_eq_single i,(p.proj i).idem]
  exact fun j g => p.off i j (Ne.symm g)

include h

theorem each_inside (e : Frame E) {N : Sq U} (g : M = extendBy E N) (i : I) :
    ∃ T, P i * M = extendBy E T := by
  have he : E*Eᴴ*P i = P i := by
    conv_lhs => rhs; rw [← p.sum_left i]
    rw [← Matrix.mul_assoc,h.inside e g,p.sum_left]
  refine ⟨restrictGate E (P i * M),?_⟩
  rw [extend_restrict,← Matrix.mul_assoc _ (P i) M,he,Matrix.mul_assoc,(e.repeats g).2]

theorem each_ne (i : I) : P i * M ≠ 0 := by
  intro hi
  obtain ⟨J,hj⟩ := h.factors
  exact p.ne i (by rw [← p.sum_right i,← hj,← Matrix.mul_assoc,hi,Matrix.zero_mul])

theorem one_of_directions (g : ∀ i, ∃ c : ℂ, P i * M = c • M) : Subsingleton I := by
  constructor
  intro i j
  by_contra hn
  obtain ⟨c,hc⟩ := g j
  have hh := Residual.fixes_of_scalar (p.proj j).idem (p.each_ne h j) hc
  apply p.each_ne h i
  rw [← hh,← Matrix.mul_assoc,p.off _ _ hn,Matrix.zero_mul]

end Pieces
end Holant
