import Holant.MeasurementPairs
import Holant.MeasurementImplementers
import Holant.Compress

/-!
# The one-copy factors in image coordinates

The original corner is compressed by a frame. All restricted labels still
span, and multiplication in these coordinates implements the two-sided
inverse supplied by exchanging the two old labels. Classical word tests on
this family now produce the normalized projective system, with exactly the
displayed paired gates.
-/

namespace Holant.Measurement
open Matrix
open scoped Kronecker
noncomputable section

variable {I A D : Type} [Fintype A] [Fintype D]
variable {P : Sq A} {M : I → Sq A} {E : Matrix A D ℂ}

theorem Projection.image (h : Projection P) (hn : P ≠ 0) :
    ∃ (B : Type) (_ : Fintype B) (_ : Nonempty B) (T : Matrix A B ℂ),
      Frame T ∧ T * Tᴴ = P := by
  have hp : OrthProj P := ⟨h.hermitian, h.idem⟩
  obtain ⟨B, inst, hb, T, ht, _, _, he⟩ :=
    hp.nonempty_frame (k := ⊤) (fun _ _ => Subfield.mem_top _) hn
  exact ⟨B, inst, hb, T, ht, he⟩

theorem Corner.compressed_span (h : Corner P M) (he : Frame E) (hp : E * Eᴴ = P) :
    Submodule.span ℂ (Set.range fun i => restrictGate E (M i)) = ⊤ := by
  classical
  let V := Submodule.span ℂ (Set.range fun i => restrictGate E (M i))
  have hs (X : Sq A) (hx : X ∈ Submodule.span ℂ (Set.range M)) : restrictGate E X ∈ V := by
    induction hx using Submodule.span_induction with
    | mem _ hm => obtain ⟨i, rfl⟩ := hm; exact Submodule.subset_span ⟨i, rfl⟩
    | zero => simp [restrictGate]
    | add X Y _ _ hx hy =>
      rw [restrictGate, Matrix.mul_add, Matrix.add_mul]
      exact V.add_mem hx hy
    | smul a X _ hx =>
      rw [restrictGate, Matrix.mul_smul, Matrix.smul_mul]
      exact V.smul_mem a hx
  apply eq_top_iff.mpr
  intro X _
  have hh := hs _ (h.full (E * X * Eᴴ))
  rw [restrictGate, ← hp, ← Matrix.mul_assoc Eᴴ, ← Matrix.mul_assoc Eᴴ,
    he.right, Matrix.mul_assoc _ (E * Eᴴ), he.left, ← Matrix.mul_assoc Eᴴ,
    ← Matrix.mul_assoc Eᴴ, he.eq, Matrix.one_mul, Matrix.mul_assoc, he.eq,
    Matrix.mul_one] at hh
  exact hh

variable [DecidableEq D]

theorem compressed_inverse (he : Frame E) (hp : E * Eᴴ = P)
    {X Y : Sq A} (hx : X * P = X) (hxy : X * Y = P) :
    restrictGate E X * restrictGate E Y = 1 := by
  unfold restrictGate
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ E Eᴴ, hp,
    Matrix.mul_assoc Eᴴ X, hx, Matrix.mul_assoc Eᴴ X, hxy, ← hp, he.right, he.eq]

def compressedLetters (E : Matrix A D ℂ) (P : Sq A) (M : I → Sq A) :=
  Set.range fun ij => restrictGate E (paired P M ij)

def compressedPairs (E : Matrix A D ℂ) (P : Sq A) (M : I → Sq A)
    (ij : Live M × Live M) : Sq (D × D) :=
  restrictGate E (paired P M ij) ⊗ₖ restrictGate E (paired P M ij.swap)

variable [Nonempty D]

theorem ScaledFrame.one_copy_rays [DecidableEq A] (h : ScaledFrame P M)
    (hne : P ≠ 0) (he : Frame E) (hp : E * Eᴴ = P)
    {S : Set (Sq D)} (ht : WordTests (compressedLetters E P M) S) :
    ∃ (_ : Fintype (wordGroup (compressedLetters E P M)))
      (R : RaySystem (wordGroup (compressedLetters E P M)) D),
      Set.range (compressedPairs E P M) = Set.range (fun g => gateOf (R.U g)) := by
  let F := compressedLetters E P M
  have hs : Submodule.span ℂ F = ⊤ := (h.pair_corner hne).compressed_span he hp
  have : Finite (wordGroup F) := ht.finite
  let : Fintype (wordGroup F) := Fintype.ofFinite _
  let R := ht.raySystem hs
  have hu (ij : Live M × Live M) :
      ∃ U : RayMatrix D, U.val = restrictGate E (paired P M ij) ∧
        (U⁻¹).val = restrictGate E (paired P M ij.swap) := by
    have hh (t : Live M × Live M) := compressed_inverse he hp
      ((h.pair_corner hne).right t) (h.inverse t)
    exact ⟨⟨_, _, hh ij, hh ij.swap⟩, rfl, rfl⟩
  refine ⟨inferInstance, R, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨ij, rfl⟩
    obtain ⟨U, hU, hUi⟩ := hu ij
    have hf : U.val ∈ F := ⟨ij, hU.symm⟩
    let g : wordGroup F := ⟨ray U, ray_mem hf⟩
    refine ⟨g, ?_⟩
    rw [compressedPairs, ← hU, ← hUi]
    exact paired_ray (ht.representative_ray g)
  · rintro _ ⟨g, rfl⟩
    obtain ⟨U, hU, hr⟩ := ht.exhausted hs g
    obtain ⟨ij, hij⟩ := hU
    obtain ⟨V, hV, hVi⟩ := hu ij
    have hvu : V = U := Units.ext (hV.trans hij)
    refine ⟨ij, ?_⟩
    rw [compressedPairs, ← hV, ← hVi, hvu]
    exact paired_ray (hr.trans (ht.representative_ray g).symm)

end
end Holant.Measurement
