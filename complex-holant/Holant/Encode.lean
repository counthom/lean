import Holant.Charts

/-! # Conversions in a successful chart -/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Replica
open Classical

variable {A B C D : Type} {k : Subfield ℂ} {Γ : Menu} {a : Bundle A} {b : Bundle B}
  {c : Bundle C} {d : Bundle D}

theorem ConeMap.kron {M : Matrix A B ℂ} {N : Matrix C D ℂ} (h : ConeMap k Γ a b M)
    (g : ConeMap k Γ c d N) : ConeMap k Γ (a ⊙ₕ c) (b ⊙ₕ d) (M ⊗ₖ N) := by
  unfold ConeMap at *
  rw [Bundle.dual_pair]
  exact ((h.pair g).interchange).same (fun _ => rfl)

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {J : Matrix A B ℂ} {L : Matrix B A ℂ} {P : Sq A}

omit [DecidableEq A] in
theorem split_projection (hp : IsIdempotentElem P) :
    ∃ J : Matrix A (Fin P.rank) ℂ, ∃ L : Matrix (Fin P.rank) A ℂ, J*L = P ∧ L*J = 1 := by
  obtain ⟨J,L,h⟩ := rank_decompose P
  have he : J*(L*J)*L = P := by rw [← Matrix.mul_assoc,← h,Matrix.mul_assoc,← h,hp.eq]
  have hu : IsUnit (L*J) := unit_of_rank (by
    rw [Fintype.card_fin]
    exact (congrArg Matrix.rank he.symm).le.trans
      ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)))
  refine ⟨J,L,h.symm,hu.mul_left_cancel (hu.mul_right_cancel ?_)⟩
  rw [Matrix.mul_one]
  calc L*J*(L*J)*(L*J) = L*(J*(L*J)*L)*J := by simp only [Matrix.mul_assoc]
       _ = L*J*(L*J) := by rw [he.trans h]; simp only [Matrix.mul_assoc]

omit [DecidableEq A] in
theorem encodes (he : L*J = 1) {T : Matrix A B ℂ} {R : Matrix B A ℂ}
    (hu : IsUnit (R*(J*L)*T)) :
    let E := (J*L)*T
    let F := (R*(J*L)*T)⁻¹*R*(J*L)
    F*E = 1 ∧ E*F = J*L := by
  let G := R*(J*L)*T
  have hg : G = R*J*(L*T) := by simp only [G,Matrix.mul_assoc]
  have hi := nonsing_inv_mul G ((isUnit_iff_isUnit_det _).mp hu)
  have hj : IsUnit (R*J) := by
    have hu' : IsUnit G := hu
    rw [hg,isUnit_iff_isUnit_det,det_mul,IsUnit.mul_iff] at hu'
    exact (isUnit_iff_isUnit_det _).mpr hu'.1
  have hs : L*T*G⁻¹*(R*J) = 1 := by
    apply hj.mul_left_cancel
    rw [← Matrix.mul_assoc (R*J) _ (R*J),← Matrix.mul_assoc (R*J) (L*T),← hg,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu),Matrix.one_mul,Matrix.mul_one]
  have hp : J*L*(J*L) = J*L := by rw [Matrix.mul_assoc,← Matrix.mul_assoc L,he,Matrix.one_mul]
  constructor
  · change G⁻¹ * R * (J*L) * (J*L*T) = 1
    rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc (J*L),hp]
    simpa only [G,Matrix.mul_assoc] using hi
  · change (J*L*T) * (G⁻¹*R*(J*L)) = J*L
    calc (J*L*T) * (G⁻¹*R*(J*L)) = J*(L*T*G⁻¹*(R*J))*L := by simp only [Matrix.mul_assoc]
         _ = J*L := by rw [hs,Matrix.mul_one]

omit [DecidableEq A] in
theorem Chart.encode (f : Chart k Γ a B)
    (hp : ConeMap k Γ a a (J*L)) (he : L*J = 1) (hu : IsUnit (f.R*(J*L)*f.T)) :
    ∃ E : Matrix A B ℂ, ∃ F : Matrix B A ℂ, F*E = 1 ∧ E*F = J*L ∧
      ConeMap k f.Δ a f.b E ∧ ConeMap k f.Δ f.b a F := by
  have h := hp.keep f.e
  have ht := coneMap_of_has f.forward
  have hr := coneMap_of_has f.backward
  obtain ⟨h₁,h₂⟩ := encodes he hu
  exact ⟨_,_,h₁,h₂,h.mul ht,((((hr.mul h).mul ht).inverse hu).mul hr).mul h⟩

end Holant.Replica
