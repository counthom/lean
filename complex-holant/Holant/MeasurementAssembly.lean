import Holant.MeasurementReorder
import Holant.MeasurementTwo

/-!
# The two-copy basis from exposed projections

Starting with the joint resolution on the space of matrices, the theorem
derives every Kraus, tester, finite-group and normalization assertion by
the shared menu rules. The conclusion records both exposure of the actual
paired tensor family and equality of its values with the ray gates.
-/

namespace Holant.Measurement
open Matrix
noncomputable section

variable {J D : Type} [Fintype J] [DecidableEq J] [Fintype D] [DecidableEq D] [Nonempty D]
variable {k : Subfield ℂ} {Γ : Menu} {a : Bundle J} {b : Bundle D}

def scaledPairs (P : J → Super D D) : J → Sq (D × D) :=
  fun j => (Fintype.card D : ℂ) • realigned (P j)

/-- Matrix-space part of the second basis lemma. Pairwise orthogonality
is not an extra hypothesis. It is enough that each nonzero projection
is orthogonal and their sum is identity. -/
theorem two_copy_basis {P : J → Super D D} (h : Exposed k Γ a (ends b) P)
    (hc : Copies k Γ a) (hq : NoQ k Γ) (hk : ∀ z ∈ k, star z ∈ k)
    (hp : ∀ j, OrthProj (P j)) (hn : ∀ j, P j ≠ 0)
    (hs : ∑ j, P j = 1) (h0 : scalarLine D ∈ Set.range P) :
    (∀ j, (P j).rank = 1) ∧
    Exposed k Γ a (b ⊙ₕ b) (scaledPairs P) ∧
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (R : RaySystem G D),
      (∀ g, ((R.U g)⁻¹).val = (R.U g).valᴴ) ∧
      Set.range (scaledPairs P) = Set.range (fun g => gateOf (R.U g)) := by
  choose I hI hne K hK he hr using fun j => image_basis (hp j) (hn j)
  let d := (Fintype.card D : ℂ)
  let L (j : J) := d • Holant.kraus (K j)
  have heq : L = (fun j => d • shuffle (P j)) := by
    funext j
    rw [← he j, shuffle_image]
  have hl : Exposed k Γ a (ends b) L := by
    rw [heq]
    exact h.shuffle_order.scale (natCast_mem k _)
  have ha : Exposed k Γ a (ends b) (fun j => (L j)ᴴ) := by
    apply hl.super_adjoint
    intro t i j r s
    simp only [L, d, Matrix.smul_apply, smul_eq_mul, star_mul, star_natCast,
      kraus_preserves (K t)]
    rw [mul_comm]
  have h1 : 1 ∈ Set.range L := by
    obtain ⟨j, hj⟩ := h0
    exact ⟨j, by rw [heq]; dsimp only; rw [hj]; exact shuffle_scalarLine⟩
  obtain ⟨ht, ht₁, ht₂⟩ := hl.joint_words ha hc hq hk h1
  have hm : ∑ j, imageMatrix (K j) = 1 := by simp only [he, hs]
  have ht₂' (j : J) : d • (Holant.kraus (K j))ᴴ ∈ Set.range (bothOrders L) := by
    have he := ht₂ j
    rw [show L j = d • Holant.kraus (K j) from rfl, conjTranspose_smul,
      show star d = d by simp [d]] at he
    exact he
  obtain ⟨hsingle, inst, R, hu, hall⟩ := two_copy_rays ht hK (images_span hm) ht₁ ht₂'
  refine ⟨fun j => ?_, h.paired_order.scale (natCast_mem k _), _,
    inferInstance, inst, R, hu, ?_⟩
  · rw [hr]
    exact Fintype.card_eq_one_iff.mpr (hsingle j)
  · have hf : scaledPairs P = fun j => twoGate (K j) := by
      funext j
      rw [scaledPairs, ← he j, realigned_image]
      rfl
    rw [hf]
    exact hall

end
end Holant.Measurement
