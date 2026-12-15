import Holant.ResidualClosure

/-!
# Simultaneous changes of coordinates

Changes may be different on distinct sectors. A single change is used on every
member of a given sector, so the selected sum transforms by the same similarity.
-/

namespace Holant.Residual
open Matrix

section OneBlock
variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Similarity in the original coordinates. -/
noncomputable def similarity (g : (Matrix D D ℂ)ˣ) : Matrix D D ℂ →+* Matrix D D ℂ where
  toFun M := ↑g * M * ↑g⁻¹
  map_zero' := by simp
  map_one' := by simp
  map_add' M N := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_mul' M N := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ (↑g⁻¹ : Matrix D D ℂ) (↑g : Matrix D D ℂ), g.inv_mul, Matrix.mul_one]

theorem similarity_trace (g : (Matrix D D ℂ)ˣ) (M : Matrix D D ℂ) :
    (similarity g M).trace = M.trace := trace_units_conj g M

theorem similarity_charpoly (g : (Matrix D D ℂ)ˣ) (M : Matrix D D ℂ) :
    (similarity g M).charpoly = M.charpoly := by
  have he : (↑g : Matrix D D ℂ)⁻¹ = ↑g⁻¹ := Matrix.inv_eq_right_inv g.mul_inv
  change ((↑g : Matrix D D ℂ) * M * (↑g⁻¹ : Matrix D D ℂ)).charpoly = M.charpoly
  rw [← he, charpoly_units_conj]

theorem similarity_isUnit_iff (g : (Matrix D D ℂ)ˣ) (M : Matrix D D ℂ) :
    IsUnit (similarity g M) ↔ IsUnit M := by
  constructor
  · intro h
    change IsUnit ((↑g : Matrix D D ℂ) * M * (↑g⁻¹ : Matrix D D ℂ)) at h
    exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left h)
  · exact fun h => h.map (similarity g)

theorem similarity_inv (g : (Matrix D D ℂ)ˣ) {M : Matrix D D ℂ} (h : IsUnit M) :
    (similarity g M)⁻¹ = similarity g M⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [← map_mul, Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h), map_one]

theorem TraceLaw.similarity {M N : Matrix D D ℂ} (h : TraceLaw M N) (g : (Matrix D D ℂ)ˣ) :
    TraceLaw (similarity g M) (similarity g N) := by
  unfold TraceLaw
  rw [← map_mul, similarity_trace, similarity_trace, similarity_trace]
  exact h

end OneBlock

variable {α I J : Type*} {V : α → Type*} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
  [Fintype J]

/-- All independent changes on the sectors. The changes from tensor powers are included. -/
abbrev Frames (V : α → Type*) [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)] :=
  ∀ a, (Matrix (V a) (V a) ℂ)ˣ

noncomputable def transform (g : Frames V) (T : I → Blocks V) : I → Blocks V :=
  fun i a => similarity (g a) (T i a)

theorem selectedSum_transform (g : Frames V) (T : I → Blocks V) (σ : J → I) (a : α) :
    selectedSum σ (transform g T) a = similarity (g a) (selectedSum σ T a) := by
  simp only [selectedSum, transform, map_sum]

theorem fullSum_transform_iff (g : Frames V) (T : I → Blocks V) (σ : J → I) :
    FullSum σ (transform g T) ↔ FullSum σ T := by
  simp only [FullSum, selectedSum_transform, similarity_isUnit_iff]

theorem normalize_transform (g : Frames V) {T : I → Blocks V} {σ : J → I}
    (h : FullSum σ T) (i : I) (a : α) :
    normalize σ (transform g T) i a = similarity (g a) (normalize σ T i a) := by
  rw [normalize, selectedSum_transform, similarity_inv _ (h a), normalize, map_mul]
  rfl

theorem Controls.transform {T : I → Blocks V} {σ : J → I}
    (h : Controls σ T) (g : Frames V) : Controls σ (transform g T) := by
  intro hu a i
  have h' := (fullSum_transform_iff g T σ).mp hu
  obtain ⟨hl, hc⟩ := h h' a i
  constructor
  · intro j
    rw [normalize_transform _ h', normalize_transform _ h']
    exact (hl j).similarity _
  · rw [normalize_transform _ h', similarity_charpoly, similarity_trace]
    exact hc

/-- A common ambient set for all tagged targets. The source family may be any
point in the original diagram cone. -/
def targetClosure (S : Set (I → Blocks V)) : Set (I → Blocks V) :=
  familyClosure {Y | ∃ F ∈ familyClosure S, ∃ g : Frames V, transform g F = Y}

theorem controls_at_target [Fintype α] [∀ a, Nonempty (V a)]
    {S : Set (I → Blocks V)} {σ : J → I} {T : I → Blocks V}
    (hs : ∀ F ∈ S, Controls σ F) (ht : T ∈ targetClosure S) : Controls σ T := by
  apply controls_of_closure _ ht
  rintro _ ⟨F, hf, g, rfl⟩
  exact (controls_of_closure hs hf).transform g

end Holant.Residual
