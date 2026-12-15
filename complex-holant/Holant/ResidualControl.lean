import Holant.ResidualSimilarity

/-!
# Residual controls from trace maximality

The rank hypothesis is only needed on original diagram families extended by right
multiplication by a single eligible point in the power closure of the selected sum.
All subsequent closure and similarity steps are conclusions, not hypotheses.
-/

namespace Holant.Residual
open Matrix

theorem inverse_over_subfield {D : Type*} [Fintype D] [DecidableEq D]
    {K : Subfield ℂ} {B : Matrix D D ℂ} (hb : ∀ i j, B i j ∈ K) (hu : IsUnit B) :
    ∀ i j, B⁻¹ i j ∈ K := by
  let M : Matrix D D K := Matrix.of fun i j => ⟨B i j, hb i j⟩
  have he : K.subtype.mapMatrix M = B := rfl
  have hm : IsUnit M.det := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    have hh := congrArg K.subtype hz
    rw [RingHom.map_det, he, map_zero] at hh
    exact ((isUnit_iff_isUnit_det _).mp hu).ne_zero hh
  have hi : B⁻¹ = K.subtype.mapMatrix M⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [← he, ← map_mul, Matrix.mul_nonsing_inv _ hm, map_one]
  rw [hi]
  exact fun i j => (M⁻¹ i j).property

variable {α I J : Type*} {V : α → Type*} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
  [Fintype J] {K : Subfield ℂ} {σ : J → I} {S : Set (I → Blocks V)} {T : I → Blocks V}

/-- Entries of a block matrix are available over the specified subfield. -/
def BlocksOver (K : Subfield ℂ) (B : Blocks V) : Prop := ∀ a i j, B a i j ∈ K

omit [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)] in
theorem selectedSum_over (σ : J → I) (ht : ∀ i, BlocksOver K (T i)) :
    BlocksOver K (selectedSum σ T) := by
  intro a i j
  rw [selectedSum, Matrix.sum_apply]
  exact K.sum_mem fun b _ => ht (σ b) a i j

/-- An instance of adjoining a gate by the power rule and contracting it against a
whole family. The coordinates on the matched space are kept throughout this step. -/
def rightPowerExtensions (K : Subfield ℂ) (σ : J → I)
    (S : Set (I → Blocks V)) : Set (I → Blocks V) :=
  {G | ∃ F ∈ S, ∃ B : Blocks V, BlocksOver K B ∧
    B ∈ zClosure blockEntries (Set.range fun n : ℕ => selectedSum σ F ^ (n + 1)) ∧
    (fun i => F i * B) = G}

variable [Fintype α]

theorem normalized_mem_extensions (ht : T ∈ S) (hk : ∀ i, BlocksOver K (T i))
    (hu : FullSum σ T) : normalize σ T ∈ rightPowerExtensions K σ S := by
  refine ⟨T, ht, fun a => (selectedSum σ T a)⁻¹, ?_, block_inverse_mem_powers _ hu, rfl⟩
  intro a
  exact inverse_over_subfield (selectedSum_over σ hk a) (hu a)

omit [Fintype α] in
/-- Closing a collection of target diagrams a second time preserves membership
in the same ambient target set. -/
theorem targetClosure_of_cones {D : Set (I → Blocks V)}
    (hd : D ⊆ targetClosure S) (ht : T ∈ familyClosure D) : T ∈ targetClosure S :=
  zClosure_trans ht hd

variable [DecidableEq α] [∀ a, Nonempty (V a)]

/-- Matrix part of Lemma 13.4. The rank hypothesis is the input from the residual
case of the maximality lemma. It concerns only eligible normalized extensions of
actual diagram families, before any changes of basis or closure of the source set. -/
theorem controls_of_maximality
    (hk : ∀ F ∈ S, ∀ i, BlocksOver K (F i))
    (hr : ∀ G ∈ rightPowerExtensions K σ S, 1 ∈ Submodule.span ℂ (Set.range G) →
      TraceRankBound (sectorAlgebra G))
    (ht : T ∈ targetClosure S) : Controls σ T := by
  apply controls_at_target _ ht
  intro F hf
  apply controls_of_rank
  intro hu
  exact hr _ (normalized_mem_extensions hf (hk _ hf) hu) hu.normalized_spans_one

end Holant.Residual
