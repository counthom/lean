import Holant.MeasurementOne

/-!
# Orthogonal projections on matrix space

An image frame gives Kraus matrices by reading the columns as matrices.
Two permutations of the projection recover the Kraus map and the paired
tensor sum. The identity on matrix space is spanned by the images of any
complete family, without a prior assumption on the ranks.
-/

namespace Holant.Measurement
open Matrix
open scoped Kronecker
noncomputable section

variable {I J D : Type} [Fintype I] [Fintype J] [Fintype D]

def imageMatrix (K : I → Sq D) : Super D D :=
  Matrix.of fun z w => ∑ i, K i z.1 z.2 * star (K i w.1 w.2)

/-- The middle two slots are interchanged. -/
def shuffle (P : Super D D) : Super D D :=
  Matrix.of fun z w => P (z.1, w.1) (z.2, w.2)

omit [Fintype D] in
theorem shuffle_image (K : I → Sq D) : shuffle (imageMatrix K) = Holant.kraus K := by
  ext ⟨i, j⟩ ⟨r, l⟩
  rw [Holant.kraus_entry]
  rfl

omit [Fintype D] in
theorem realigned_image (K : I → Sq D) :
    realigned (imageMatrix K) = ∑ i, K i ⊗ₖ (K i)ᴴ := by
  ext ⟨i, l⟩ ⟨j, r⟩
  rw [realigned_entry, Matrix.sum_apply]
  rfl

theorem image_action (K : I → Sq D) (X : Sq D) :
    act (imageMatrix K) X = ∑ i, ((K i)ᴴ * X).trace • K i := by
  apply flat_injective
  rw [flat_act, flat_sum]
  funext z
  simp only [mulVec, dotProduct, flat_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    imageMatrix, of_apply, Finset.sum_mul, ← flat_inner, Pi.star_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl fun w _ => by simp only [flat]; ring

variable [DecidableEq D]

theorem image_basis {P : Super D D} (h : OrthProj P) (hn : P ≠ 0) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (K : I → Sq D),
      HSOrthonormal K ∧ imageMatrix K = P ∧ P.rank = Fintype.card I := by
  classical
  have hp : Projection P := ⟨h.herm.eq, h.idem⟩
  obtain ⟨I, inst, hne, E, he, hr⟩ := hp.image hn
  let K (i : I) := square (fun z => E z i)
  have heq (i j : I) : ((K i)ᴴ * K j).trace = (1 : Sq I) i j := by
    rw [← flat_inner, ← he.eq]
    rfl
  refine ⟨I, inst, hne, K, ⟨fun i => (heq i i).trans (one_apply_eq _),
    fun i j hij => (heq i j).trans (one_apply_ne hij)⟩, ?_, ?_⟩
  · rw [← hr]
    rfl
  · have hh := hp.trace_rank.symm
    rw [← hr, trace_mul_comm, he.eq, trace_one, hr] at hh
    exact_mod_cast hh

theorem images_span {I : J → Type} [∀ j, Fintype (I j)] {K : ∀ j, I j → Sq D}
    (h : ∑ j, imageMatrix (K j) = 1) :
    Submodule.span ℂ (Set.range fun p : (j : J) × I j => K p.1 p.2) = ⊤ := by
  apply eq_top_iff.mpr
  intro X _
  have hx : X = ∑ j, ∑ i, ((K j i)ᴴ * X).trace • K j i := by
    conv_lhs => rw [← act_one X, ← h, sum_act]
    simp only [image_action]
  rw [hx]
  apply Submodule.sum_mem
  intro j _
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, i⟩, rfl⟩)

/-- The projection onto the identity line on the matrix space. -/
def scalarLine (D : Type) [Fintype D] [DecidableEq D] : Super D D :=
  Matrix.of fun z w => (Fintype.card D : ℂ)⁻¹ * (1 : Sq D) z.1 z.2 * (1 : Sq D) w.1 w.2

theorem scalarLine_action (X : Sq D) :
    act (scalarLine D) X = (X.trace / Fintype.card D) • (1 : Sq D) := by
  ext i j
  change (scalarLine D *ᵥ flat X) (i,j) = _
  by_cases hij : i = j
  · subst j
    simp [mulVec, dotProduct, scalarLine, flat, Fintype.sum_prod_type, one_apply, trace,
      ← Finset.sum_mul, div_eq_mul_inv, mul_comm]
  · simp [mulVec, dotProduct, scalarLine, one_apply, hij]

theorem shuffle_scalarLine [Nonempty D] :
    (Fintype.card D : ℂ) • shuffle (scalarLine D) = (1 : Super D D) := by
  have hd : (Fintype.card D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext ⟨i, j⟩ ⟨r, l⟩
  by_cases hi : i = r <;> by_cases hj : j = l <;>
    simp [shuffle, scalarLine, one_apply, hi, hj, hd]

end
end Holant.Measurement
