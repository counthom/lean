import Holant.TraceContext

/-!
# Inverses on a supported subspace and local identities

If multiplication by a sandwich preserves rank, a polynomial limit of
positive powers gives an idempotent in the same closed semigroup.
-/

open Matrix
open scoped Pointwise
noncomputable section
namespace Holant.Visibility
open Classical Module
variable {A : Type} [Fintype A] [DecidableEq A] {C : Context A} {e s t m n : Sq A}

theorem Context.powers (h : s ∈ C.S) {x : Sq A}
    (l : x ∈ Residual.zClosure Residual.matrixEntries
      (Set.range fun i : ℕ => s ^ (i + 1))) : x ∈ C.S := by
  apply C.closed
  refine zClosure_mono ?_ (zClosure_iff.mpr l)
  rintro _ ⟨i,rfl⟩
  exact ⟨1,_,Words.pow_pos (fun _ a _ b => C.mul a b) h i,(one_smul ℂ _).symm⟩

theorem Context.support {D : Type} [Fintype D] [DecidableEq D]
    {J : Matrix A D ℂ} {L : Matrix D A ℂ} {y : Sq D}
    (p : L * J = 1) (u : IsUnit y) (m : J * y * L ∈ C.S) : J * y⁻¹ * L ∈ C.S :=
  Context.powers m (Residual.supported_inverse_mem_powers p u)

omit [DecidableEq A] in
theorem sandwich_unit {D : Type} [Fintype D] [DecidableEq D]
    (J : Matrix A D ℂ) (L : Matrix D A ℂ) (s : Sq A)
    (h : Fintype.card D ≤ (J*L*s*(J*L)).rank) : IsUnit (L*s*J) := by
  have e : J*L*s*(J*L) = J*(L*s*J)*L := by simp only [Matrix.mul_assoc]
  rw [e] at h
  exact unit_of_rank (h.trans ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)))

theorem Context.local_id (x : s ∈ C.S) (y : t ∈ C.S) (r : s.rank ≤ (s*t*s).rank) :
    ∃ e ∈ C.S, IsIdempotentElem e ∧ e * s = s ∧ e.rank ≤ s.rank := by
  obtain ⟨J,L,h⟩ := rank_decompose s
  let M := L * t * J
  have u : IsUnit M := sandwich_unit J L t (by rw [← h,Fintype.card_fin]; exact r)
  have a : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp u)
  have b : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp u)
  let R := M⁻¹ * (L*t)
  have p : R * J = 1 := by unfold R; rw [Matrix.mul_assoc]; exact a
  have z : J * M * R ∈ C.S := by
    change J * M * (M⁻¹ * (L*t)) ∈ C.S
    rw [← Matrix.mul_assoc,Matrix.mul_assoc J M,b,Matrix.mul_one,← Matrix.mul_assoc,← h]
    exact C.mul x y
  have l := C.mul z (Context.support p u z)
  rw [← Matrix.mul_assoc _ (J*M⁻¹) R,← Matrix.mul_assoc _ J M⁻¹,Matrix.mul_assoc _ R J,p,Matrix.mul_one,
    Matrix.mul_assoc J M,b,Matrix.mul_one] at l
  refine ⟨_,l,?_,?_,?_⟩
  · show J*R*(J*R) = J*R
    rw [← Matrix.mul_assoc _ J R,Matrix.mul_assoc J R J,p,Matrix.mul_one]
  · refine (congrArg (J * R * ·) h).trans (Eq.trans ?_ h.symm)
    rw [← Matrix.mul_assoc _ J L,Matrix.mul_assoc J R J,p,Matrix.mul_one]
  · exact (rank_mul_le_left _ _).trans ((rank_le_card_width J).trans_eq (Fintype.card_fin _))

end Holant.Visibility
