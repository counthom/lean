import Holant.MeasurementAssembly
import Holant.MeasurementDisplay

/-!
# Matrix-space projections with repeated or zero labels

Only the nonzero projections in the resolution need an image basis. The
word test is performed on the full displayed alphabet. Thus there is no
physical choice of a representative for each nonzero value.
-/

namespace Holant.Measurement
open Matrix
noncomputable section

variable {W D I J : Type} [Fintype W] [Fintype D]
  {k : Subfield ℂ} {Γ : Menu} {a : Bundle I} {w : Bundle W}

theorem Displays.scale {E : TraceEmbedding D W} {M : I → Sq D} (h : Displays k Γ a w E M)
    {c : ℂ} (hc : c ∈ k) : Displays k Γ a w E (fun i => c • M i) := by
  simp only [Displays, map_smul]
  exact Exposed.scale h hc

variable [DecidableEq D] [Fintype I] [DecidableEq I]

theorem Displays.joint_words {E : TraceEmbedding D W} {M : I → Sq D}
    (h : Displays k Γ a w E M) (ha : Displays k Γ a w E (fun i => (M i)ᴴ))
    (hc : Copies k Γ a) (hq : NoQ k Γ) (hk : ∀ z ∈ k, star z ∈ k) (h1 : 1 ∈ Set.range M) :
    WordTests (Set.range (bothOrders M)) {T | Has k Γ w (E.repr T)} ∧
    (∀ i, M i ∈ Set.range (bothOrders M)) ∧ (∀ i, (M i)ᴴ ∈ Set.range (bothOrders M)) := by
  have hf : Displays k Γ (a ⊙ₕ a) w E (bothOrders M) :=
    Displays.product (M := M) (N := fun i => (M i)ᴴ) h ha
  obtain ⟨i, hi⟩ := h1
  have hm (r : I) : M r ∈ Set.range (bothOrders M) :=
    ⟨(r, i), by rw [bothOrders, hi, conjTranspose_one, Matrix.mul_one]⟩
  have hn (r : I) : (M r)ᴴ ∈ Set.range (bothOrders M) :=
    ⟨(i, r), by rw [bothOrders, hi, Matrix.one_mul]⟩
  refine ⟨hf.word_tests_adjoint (hc.product hc) hq hk (hi ▸ hm i) ?_, hm, hn⟩
  intro t
  have he : (bothOrders M t)ᴴ = bothOrders M t.swap := by
    simp only [bothOrders, Prod.fst_swap, Prod.snd_swap, conjTranspose_mul,
      conjTranspose_conjTranspose]
  rw [he]
  exact hf.pin (hc.product hc) _

/-- Sufficient data from the primitive central projections. In particular
there is no rank hypothesis. The scalar projection supplies the identity
letter after the dimension correction. -/
def BlockLetters (M : I → Super D D) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (P : J → Super D D),
    Presents M P ∧ (∀ j, OrthProj (P j)) ∧ (∀ j, P j ≠ 0) ∧
    ∑ j, P j = 1 ∧ scalarLine D ∈ Set.range P

namespace BlockLetters
variable {M : I → Super D D}

omit [Fintype I] [DecidableEq I] in
theorem hermitian (h : BlockLetters M) (i : I) : (M i).IsHermitian := by
  obtain ⟨_, _, _, hf, hp, _⟩ := h
  rcases hf.valid i with hz | ⟨j, he⟩
  · rw [hz]
    exact isHermitian_zero
  · rw [he]
    exact (hp j).herm

variable [Nonempty D]

theorem basis (h : BlockLetters M) {E : TraceEmbedding (D × D) W}
    (hl : Displays k Γ a w E (fun i => shuffle (M i)))
    (ha : Displays k Γ a w E (fun i => (shuffle (M i))ᴴ))
    (hc : Copies k Γ a) (hq : NoQ k Γ) (hk : ∀ z ∈ k, star z ∈ k) :
    (∀ i, M i ≠ 0 → (M i).rank = 1) ∧
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (R : RaySystem G D),
      (∀ g, ((R.U g)⁻¹).val = (R.U g).valᴴ) ∧
      Presents (scaledPairs M) (fun g => gateOf (R.U g)) := by
  obtain ⟨J, _, P, hf, hp, hn, hs, h0⟩ := h
  choose L hL hne K hK he hr using fun j => image_basis (hp j) (hn j)
  let d := (Fintype.card D : ℂ)
  let A (i : I) := d • shuffle (M i)
  have hl' : Displays k Γ a w E A := hl.scale (natCast_mem k _)
  have ha' : Displays k Γ a w E (fun i => (A i)ᴴ) := by
    simp only [A, d, conjTranspose_smul, star_natCast]
    exact ha.scale (natCast_mem k _)
  have h1 : 1 ∈ Set.range A := by
    obtain ⟨j, hj⟩ := h0
    obtain ⟨i, hi⟩ := hf.full j
    exact ⟨i, by dsimp only [A]; rw [hi, hj]; exact shuffle_scalarLine⟩
  obtain ⟨ht, ht₁, ht₂⟩ := hl'.joint_words ha' hc hq hk h1
  have hm : ∑ j, imageMatrix (K j) = 1 := by simp only [he, hs]
  have hw (j : J) : ∃ i, A i = d • Holant.kraus (K j) := by
    obtain ⟨i, hi⟩ := hf.full j
    exact ⟨i, by dsimp only [A]; rw [hi, ← he j, shuffle_image]⟩
  have h₁ (j : J) : d • Holant.kraus (K j) ∈ Set.range (bothOrders A) := by
    obtain ⟨i, hi⟩ := hw j
    exact hi ▸ ht₁ i
  have h₂ (j : J) : d • (Holant.kraus (K j))ᴴ ∈ Set.range (bothOrders A) := by
    obtain ⟨i, hi⟩ := hw j
    have hh := ht₂ i
    rw [hi, conjTranspose_smul, show star d = d by simp [d]] at hh
    exact hh
  obtain ⟨hsingle, inst, R, hu, hall⟩ := two_copy_rays ht hK (images_span hm) h₁ h₂
  have hg (i : I) (j : J) (hi : M i = P j) : scaledPairs M i = twoGate (K j) := by
    rw [scaledPairs, hi, ← he j, realigned_image]
    rfl
  refine ⟨?_, _, inferInstance, inst, R, hu, ?_, ?_⟩
  · intro i hne
    obtain ⟨j, hj⟩ := (hf.valid i).resolve_left hne
    rw [hj, hr]
    exact Fintype.card_eq_one_iff.mpr (hsingle j)
  · intro i
    rcases hf.valid i with hz | ⟨j, hj⟩
    · left
      rw [scaledPairs, hz, show realigned (0 : Super D D) = 0 from rfl, smul_zero]
    · have hmem : twoGate (K j) ∈ Set.range (fun g => gateOf (R.U g)) :=
        by rw [← hall]; exact ⟨j, rfl⟩
      obtain ⟨g, hh⟩ := hmem
      exact Or.inr ⟨g, (hg i j hj).trans hh.symm⟩
  · intro g
    have hmem : gateOf (R.U g) ∈ Set.range (fun j => twoGate (K j)) := by
      rw [hall]
      exact ⟨g, rfl⟩
    obtain ⟨j, hj⟩ := hmem
    obtain ⟨i, hi⟩ := hf.full j
    exact ⟨i, (hg i j hi).trans hj⟩

end BlockLetters
end
end Holant.Measurement
