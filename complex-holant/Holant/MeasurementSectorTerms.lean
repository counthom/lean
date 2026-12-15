import Holant.MeasurementUniformWords

/-!
# Weighted words with varying groups

Two tuples in the disjoint union of the alphabets select the character
and the word. Each row contributes the crossed trace divided by the cube
of the sector dimension. On matching sectors this is the pairing divided
by the group order. A nonzero word forces both tuples into the same
sector, so that no external choice of a sector is required.
-/

namespace Holant.Measurement.Corners
open Matrix
noncomputable section

variable {W B J A : Type} {D G : B → Type}
  [Fintype W] [Fintype J] [DecidableEq J] [Nonempty J] [Fintype A]
  [∀ b, DecidableEq (D b)] [∀ b, Fintype (D b)]
  [∀ b, CommGroup (G b)] [∀ b, Fintype (G b)] (S : Corners W D)
  (P : ∀ b, RaySystem (G b) (D b))

def amplitude (x y : Σ b, G b) : ℂ :=
  reciprocal D x ^ 3 * crossed (S.paired P x * S.paired P y)

def summand (e : A ≃ (J → W)) (v : J → J ⊕ J → ℤ) (i : J)
    (x y : Σ b, G b) : Sq (A × A) :=
  S.amplitude P x y • S.embeddedPower P e (v i) y

theorem amplitude_other {x y : Σ b, G b} (hn : x.1 ≠ y.1) : S.amplitude P x y = 0 := by
  rw [amplitude, S.other_trace _ _ _ hn, mul_zero]

variable [DecidableEq A] (e : A ≃ (J → W)) (v : J → J ⊕ J → ℤ)

def term (s t : J → Σ b, G b) : Sq (A × A) :=
  (Finset.univ.toList.map fun i => S.summand P e v i (s i) (t i)).prod

theorem uniform_of_nonzero (s t : J → Σ b, G b) (hn : S.term P e v s t ≠ 0) :
    ∃ (b : B) (x y : J → G b), sameSector b x = s ∧ sameSector b y = t := by
  let L (i : J) := S.summand P e v i (s i) (t i)
  have he (i : J) : ∃ T, L i = (S.replicas (doubles e)).into (t i).1 T := by
    refine ⟨S.amplitude P (s i) (t i) • powered (v i) ((P (t i).1).U (t i).2), ?_⟩
    rw [into_smul]
    rfl
  have hi (i : J) : i ∈ Finset.univ.toList := Finset.mem_toList.mpr (Finset.mem_univ _)
  have hl : (Finset.univ : Finset J).toList ≠ [] := by
    obtain ⟨j⟩ := ‹Nonempty J›
    exact fun h => (by simpa [h] using hi j)
  obtain ⟨b, M, hf, _⟩ :=
    (S.replicas (doubles e)).compatible (fun i => (t i).1) L he _ hl hn
  have ht (i : J) := hf i (hi i)
  have hs (i : J) : (s i).1 = b := by
    rw [← ht i]
    by_contra hu
    apply hn
    apply List.prod_eq_zero
    exact List.mem_map.mpr ⟨i, hi i, by rw [summand, S.amplitude_other P hu, zero_smul]⟩
  obtain ⟨x, hx⟩ := sameSector_exists s b hs
  obtain ⟨y, hy⟩ := sameSector_exists t b ht
  exact ⟨b, x, y, hx, hy⟩

variable [∀ b, Nonempty (D b)]

theorem amplitude_same (b : B) (g h : G b) :
    S.amplitude P ⟨b, g⟩ ⟨b, h⟩ =
      (Fintype.card (G b) : ℂ)⁻¹ * ((P b).omega g h : ℂ) := by
  rw [amplitude, S.product_trace, crossed_product, (P b).omega_as_trace,
    (P b).size, Nat.cast_pow, reciprocal, div_eq_mul_inv, ← inv_pow]
  ring

theorem term_same (b : B) (s t : J → G b) :
    S.term P e v (sameSector b s) (sameSector b t) =
      (S.replicas (doubles e)).into b
        ((Fintype.card (J → G b) : ℂ)⁻¹ •
          (((∏ i, (P b).omega (s i) (t i) : ℂˣ) : ℂ) • (P b).action v t)) := by
  have hl : (Finset.univ : Finset J).toList ≠ [] := by
    obtain ⟨j⟩ := ‹Nonempty J›
    intro hz
    have hu := Finset.mem_toList.mpr (Finset.mem_univ j)
    simp [hz] at hu
  simp only [term, summand, sameSector, S.amplitude_same, embeddedPower]
  rw [ordered_scalar, ordered_into _ _ _ _ hl, Finset.prod_map_toList, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, ← Units.coe_prod, Fintype.card_fun, Nat.cast_pow,
    ← inv_pow, into_smul, into_smul, mul_smul]
  rfl

end
end Holant.Measurement.Corners
