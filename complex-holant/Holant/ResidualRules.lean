import Holant.ResidualControl
import Holant.ResidualStable
import Holant.Rules

/-!
# Power constructions in the finite derivation rules

The zero-locus definition agrees with the coordinate definition used by the
menu rules. Inverses and stable projections are obtained without extending the
coefficient field or changing the old list.
-/

namespace Holant
open Matrix

theorem Residual.closure_eq {U : Type*} {ι : Type} (c : U → ι → ℂ) (S : Set U) :
    Residual.zClosure c S = Holant.zClosure c S :=
  Set.ext fun _ => Residual.mem_zClosure_iff

variable {V : Type} [Fintype V] [DecidableEq V] {A E : Sq V}

theorem PowerPoint.of_residual
    (h : E ∈ Residual.zClosure Residual.matrixEntries (Set.range fun m : ℕ => A ^ (m + 1))) :
    PowerPoint A E := Residual.mem_zClosure_iff.mp h

theorem PowerPoint.matrixInverse (h : IsUnit A) : PowerPoint A A⁻¹ :=
  .of_residual (Residual.matrix_inverse_mem_powers h)

theorem Residual.StableProjector.support (h : Residual.StableProjector A E)
    (ha : A.IsHermitian) : SupportProjection A E := by
  obtain ⟨n, hn⟩ := h.stable
  obtain ⟨_, B, hb, _⟩ := hn _ (Nat.le_succ n)
  refine ⟨h.hermitian ha, h.idem.eq, h.fixes ha, A ^ n * B, ?_⟩
  rw [← Matrix.mul_assoc, ← pow_succ', ← hb]

variable {K : Subfield ℂ} {Λ Γ : Menu} {a : Bundle V}

/-- The inverse can be named by a single use of rule 3. -/
theorem Reach.matrixInverse (h : Reach K Λ Γ) (d : Has K Γ a A) (hu : IsUnit A) :
    Reach K Λ (arrow a a A⁻¹ :: Γ) :=
  h.power d (.matrixInverse hu)
    (Residual.inverse_over_subfield (fun i j => Draw.over d h.over (i, j)) hu)

/-- The stable projector can be named by a single use of rule 3. -/
theorem Reach.stableImage (h : Reach K Λ Γ) (d : Has K Γ a A) :
    ∃ P : Sq V, Residual.StableProjector A P ∧ Reach K Λ (arrow a a P :: Γ) := by
  have ha (i j) : A i j ∈ K := Draw.over d h.over (i, j)
  obtain ⟨P, hp, hz, hk⟩ := Residual.exists_stable_projector_over ha
  exact ⟨P, hp, h.power d (.of_residual hz) hk⟩

/-- Hermitian support needs no positivity or algebraic closure assumption on K. -/
theorem Reach.hermitianSupport (h : Reach K Λ Γ) (d : Has K Γ a A) (ha : A.IsHermitian) :
    ∃ P : Sq V, SupportProjection A P ∧ Reach K Λ (arrow a a P :: Γ) := by
  obtain ⟨P, hp, hr⟩ := h.stableImage d
  exact ⟨P, hp.support ha, hr⟩

end Holant
