import Holant.Blocks
import Holant.Scalars
import Holant.Rules

/-!
# Structural properties of a signature set

Three universal statements about the *same* finite list and all its
descendants. The assumptions on a three-way flattening require both
orientations together at a single descendant.
-/

open Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Holant
open Classical

variable (k : Subfield ℂ) (Λ : Menu)

/-- The absence of (Q), over coefficient field k. -/
def NoQ : Prop :=
  ∀ ⦃Γ⦄, Reach k Λ Γ → ∀ {A B : Type} (a : Bundle A) (b : Bundle B)
    (H : Sq (A × B)), Has k Γ (a ⊙ₕ b) H → H.PosDef →
      Factors (A := A) (B := B) (R := ℂ) H

/-- All two-wire semidefinite gates, including the singular ones. -/
def PositiveBlocks : Prop :=
  ∀ ⦃Γ⦄, Reach k Λ Γ → ∀ {A B : Type} [Fintype A] [Fintype B]
    (a : Bundle A) (b : Bundle B) (H : Sq (A × B)),
    Has k Γ (a ⊙ₕ b) H → H.PosSemidef → BlockForm H

/-- Quantification over all bundles also allows empty groups. -/
def ThreeGroups : Prop :=
  ∀ ⦃Γ⦄, Reach k Λ Γ → ∀ {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (a : Bundle A) (b : Bundle B) (c : Bundle C) (F : Matrix (A × B) C ℂ),
    Draw k Γ ((a ⊙ₕ b) ⊙ₕ c) (fun i => F i.1 i.2) →
    Draw k Γ ((a ⊙ₕ b) ⊙ₕ c).dual (fun i => star (F i.1 i.2)) → Triangle F

variable {k Λ} {Γ : Menu}

theorem PositiveBlocks.noQ (h : PositiveBlocks k Λ) : NoQ k Λ := by
  intro Γ hΓ A B a b H hd hp
  have ha := a.nonempty
  have hb := b.nonempty
  let fa := @Fintype.ofFinite A a.finite
  let fb := @Fintype.ofFinite B b.finite
  exact (h hΓ a b H hd hp.posSemidef).factors hp

theorem PositiveBlocks.threeGroups (h : PositiveBlocks k Λ) : ThreeGroups k Λ := by
  intro Γ hΓ A B C _ _ _ a b c F hd hg
  exact (triangle_iff_blocks F).mpr
    (h hΓ a b _ (hd.marginal hg) (posSemidef_self_mul_conjTranspose _))

variable [IsAlgClosed k]

/-- The gate can be adjoined by a single power position. -/
theorem Reach.sqrt {A : Type} [Fintype A] [DecidableEq A] (h : Reach k Λ Γ)
    {a : Bundle A} {M : Sq A} (d : Has k Γ a M) (hp : M.PosSemidef) :
    Reach k Λ (arrow a a (CFC.sqrt M) :: Γ) := by
  have ho : Over k M := fun i j => Draw.over d h.over (i,j)
  exact h.power d (.sqrt hp) (ho.sqrt hp)

theorem ThreeGroups.positiveBlocks (h : ThreeGroups k Λ) : PositiveBlocks k Λ := by
  intro Γ hΓ A B _ _ a b H hd hp
  have hx := hΓ.sqrt hd hp
  have hf : Has k (arrow (a ⊙ₕ b) (a ⊙ₕ b) (CFC.sqrt H) :: Γ) (a ⊙ₕ b)
      (CFC.sqrt H) := Has.named (by exact List.mem_cons_self)
  have he : (CFC.sqrt H).IsHermitian := (CFC.sqrt_nonneg H).posSemidef.isHermitian
  have ht := h hx a b (a ⊙ₕ b).dual (CFC.sqrt H) hf (Draw.reversed_of_hermitian hf he)
  have hb := (triangle_iff_blocks _).mp ht
  rwa [he.eq, ← sq, CFC.sq_sqrt _ hp.nonneg] at hb

theorem blocks_iff_threeGroups : PositiveBlocks k Λ ↔ ThreeGroups k Λ :=
  ⟨PositiveBlocks.threeGroups, ThreeGroups.positiveBlocks⟩

theorem ThreeGroups.noQ (h : ThreeGroups k Λ) : NoQ k Λ := h.positiveBlocks.noQ

/-- Specialization to finite ordinary input sets. Only the original entries
are assumed algebraic. Rule 2 can replace the whole list. -/
theorem structure_of_set {I : Type} [Finite I] [Nonempty I]
    (F : Finset (Signature I)) (h : ∀ f ∈ F, ∀ i, f.value i ∈ algNumbers) :
    Reach algNumbers (Signature.initial F) (Signature.initial F) ∧
    (PositiveBlocks algNumbers (Signature.initial F) ↔
      ThreeGroups algNumbers (Signature.initial F)) ∧
    (ThreeGroups algNumbers (Signature.initial F) → NoQ algNumbers (Signature.initial F)) :=
  ⟨.start (Signature.initial_over h), blocks_iff_threeGroups, ThreeGroups.noQ⟩

end Holant
