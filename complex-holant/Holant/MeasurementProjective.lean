import Holant.MeasurementRays
import Holant.MeasurementWordTests
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The finite projective group of a family containing identity

The group is the actual subgroup generated in the quotient by scalar
matrices. Each inverse has a representative that is a product of the
original letters. Orthogonality gives linear independence even before
finiteness is known. A spanning family already represents every ray.
-/

namespace Holant.Measurement
open Matrix
noncomputable section

variable {D : Type*} [Fintype D] [DecidableEq D]

instance scalar_normal : (scale D).range.Normal := by
  apply Subgroup.normal_of_le_center
  rintro _ ⟨z, rfl⟩
  exact Subgroup.mem_center_iff.mpr (fun U => (scale_commutes z U).eq.symm)

abbrev Projective (D : Type*) [Fintype D] [DecidableEq D] :=
  RayMatrix D ⧸ (scale D).range

def ray : RayMatrix D →* Projective D := QuotientGroup.mk' _

theorem ray_eq {U V : RayMatrix D} : ray U = ray V ↔ ∃ z, U = scale D z * V := by
  change (↑U : Projective D) = ↑V ↔ _
  rw [QuotientGroup.eq_iff_div_mem]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, (div_eq_iff_eq_mul.mp hz.symm)⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, (div_eq_iff_eq_mul.mpr hz).symm⟩

theorem scalar_ray {U : RayMatrix D} {c : ℂ} (hc : c ≠ 0)
    (hu : U.val = c • (1 : Matrix D D ℂ)) : ray U = 1 := by
  apply (QuotientGroup.eq_one_iff _).mpr
  exact ⟨Units.mk0 c hc, Units.ext ((scale_val _).trans hu.symm)⟩

def wordGroup (F : Set (Matrix D D ℂ)) : Subgroup (Projective D) :=
  Subgroup.closure (ray '' {U | U.val ∈ F})

theorem ray_mem {F : Set (Matrix D D ℂ)} {U : RayMatrix D} (h : U.val ∈ F) :
    ray U ∈ wordGroup F := Subgroup.subset_closure ⟨U, h, rfl⟩

variable [Nonempty D]

theorem orthogonal_independent {I : Type*} (U : I → RayMatrix D)
    (h : ∀ i j, i ≠ j → ((U i).val * ((U j)⁻¹).val).trace = 0) :
    LinearIndependent ℂ (fun i => (U i).val) := by
  apply linearIndependent_iff'.mpr
  intro s c hc i hi
  have hh := congrArg (fun M => (M * ((U i)⁻¹).val).trace) hc
  simp only [Matrix.sum_mul, trace_sum, Matrix.smul_mul, trace_smul, smul_eq_mul,
    Matrix.zero_mul, Matrix.trace_zero] at hh
  rw [Finset.sum_eq_single_of_mem i hi (fun j _ hj => by rw [h _ _ hj, mul_zero]),
    ← Units.val_mul, mul_inv_cancel, Units.val_one, trace_one] at hh
  exact (mul_eq_zero.mp hh).resolve_right (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

namespace WordTests
variable {F S : Set (Matrix D D ℂ)} (h : WordTests F S)
include h

theorem ray_order {U : RayMatrix D} (hu : U.val ∈ Submonoid.closure F) :
    ∃ n : ℕ, 0 < n ∧ ray U ^ n = 1 := by
  obtain ⟨n, hn, c, hc, he⟩ := h.projective_order hu U.ne_zero
  rw [← Units.val_pow_eq_pow_val] at he
  exact ⟨n, hn, (map_pow ray U n).symm.trans (scalar_ray hc he)⟩

theorem product_representative {g : Projective D} (hg : g ∈ wordGroup F) :
    ∃ U : RayMatrix D, U.val ∈ Submonoid.closure F ∧ ray U = g := by
  unfold wordGroup at hg
  induction hg using Subgroup.closure_induction with
  | mem _ he =>
    obtain ⟨U, hu, rfl⟩ := he
    exact ⟨U, Submonoid.subset_closure hu, rfl⟩
  | one => exact ⟨1, (Submonoid.closure F).one_mem, map_one _⟩
  | mul _ _ _ _ hx hy =>
    obtain ⟨U, hu, rfl⟩ := hx
    obtain ⟨V, hv, rfl⟩ := hy
    exact ⟨U * V, (Submonoid.closure F).mul_mem hu hv, map_mul _ _ _⟩
  | inv _ _ hx =>
    obtain ⟨U, hu, rfl⟩ := hx
    obtain ⟨n, hn, he⟩ := h.ray_order hu
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    refine ⟨U ^ m, ?_, ?_⟩
    · rw [Units.val_pow_eq_pow_val]
      exact (Submonoid.closure F).pow_mem hu m
    · rw [pow_succ] at he
      rw [map_pow]
      exact eq_inv_of_mul_eq_one_left he

theorem normalized_representative (g : wordGroup F) :
    ∃ U : RayMatrix D, U.val ∈ Submonoid.closure F ∧ ray U = g.val ∧ (g = 1 → U = 1) := by
  by_cases hg : g = 1
  · subst g
    exact ⟨1, (Submonoid.closure F).one_mem, map_one _, fun _ => rfl⟩
  obtain ⟨U, hu, he⟩ := h.product_representative g.property
  exact ⟨U, hu, he, fun hh => (hg hh).elim⟩

def representative (g : wordGroup F) : RayMatrix D := (h.normalized_representative g).choose

theorem representative_product (g : wordGroup F) :
    (h.representative g).val ∈ Submonoid.closure F :=
  (h.normalized_representative g).choose_spec.1

theorem representative_ray (g : wordGroup F) : ray (h.representative g) = g.val :=
  (h.normalized_representative g).choose_spec.2.1

theorem representative_one : h.representative 1 = 1 :=
  (h.normalized_representative 1).choose_spec.2.2 rfl

theorem representative_mul (g k : wordGroup F) :
    ∃ z, h.representative g * h.representative k = scale D z * h.representative (g * k) := by
  apply ray_eq.mp
  rw [map_mul, h.representative_ray, h.representative_ray, h.representative_ray]
  rfl

theorem representative_trace (g : wordGroup F) (hg : g ≠ 1) : (h.representative g).val.trace = 0 := by
  by_contra ht
  obtain ⟨c, hc, he⟩ := h.scalar_of_trace (h.representative_product g) ht
  exact hg (Subtype.ext ((h.representative_ray g).symm.trans (scalar_ray hc he)))

theorem representative_orthogonal (g k : wordGroup F) (hne : g ≠ k) :
    ((h.representative g).val * ((h.representative k)⁻¹).val).trace = 0 := by
  have hr : ray (h.representative g * (h.representative k)⁻¹) =
      ray (h.representative (g * k⁻¹)) := by
    rw [map_mul, map_inv, h.representative_ray, h.representative_ray, h.representative_ray]
    rfl
  obtain ⟨c, hc⟩ := ray_eq.mp hr
  rw [← Units.val_mul, hc, scale_val_mul, trace_smul,
    h.representative_trace _ (fun he => hne (mul_inv_eq_one.mp he)), smul_zero]

theorem representative_independent :
    LinearIndependent ℂ (fun g => (h.representative g).val) :=
  orthogonal_independent _ h.representative_orthogonal

theorem finite : Finite (wordGroup F) := h.representative_independent.finite

theorem size_bound [Fintype (wordGroup F)] :
    Fintype.card (wordGroup F) ≤ Fintype.card D ^ 2 := by
  have he := h.representative_independent.fintype_card_le_finrank
  rwa [Module.finrank_matrix, Module.finrank_self, mul_one, ← pow_two] at he

theorem spanning (hs : Submodule.span ℂ F = ⊤) :
    Submodule.span ℂ (Set.range fun g => (h.representative g).val) = ⊤ := by
  apply eq_top_iff.mpr
  rw [← hs]
  apply Submodule.span_le.mpr
  intro A ha
  by_cases hn : A = 0
  · rw [hn]
    exact Submodule.zero_mem _
  obtain ⟨U, rfl⟩ := h.invertible (Submonoid.subset_closure ha) hn
  let g : wordGroup F := ⟨ray U, ray_mem ha⟩
  obtain ⟨z, hz⟩ := ray_eq.mp (h.representative_ray g).symm
  change U = _ at hz
  rw [hz, scale_val_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)

theorem size [Fintype (wordGroup F)] (hs : Submodule.span ℂ F = ⊤) :
    Fintype.card (wordGroup F) = Fintype.card D ^ 2 := by
  have he := finrank_span_eq_card h.representative_independent
  rw [h.spanning hs, finrank_top, Module.finrank_matrix, Module.finrank_self,
    mul_one, ← pow_two] at he
  exact he.symm

def raySystem [Fintype (wordGroup F)] (hs : Submodule.span ℂ F = ⊤) :
    RaySystem (wordGroup F) D where
  U := h.representative
  one := h.representative_one
  projective := h.representative_mul
  trace_zero := h.representative_trace
  size := h.size hs

theorem exhausted (hs : Submodule.span ℂ F = ⊤) (g : wordGroup F) :
    ∃ U : RayMatrix D, U.val ∈ F ∧ ray U = g.val := by
  by_contra! hne
  let V := ((h.representative g)⁻¹).val
  have hz (A : Matrix D D ℂ) (ha : A ∈ Submodule.span ℂ F) : (A * V).trace = 0 := by
    induction ha using Submodule.span_induction with
    | mem A ha =>
      by_cases hn : A = 0
      · rw [hn, Matrix.zero_mul, trace_zero]
      obtain ⟨U, rfl⟩ := h.invertible (Submonoid.subset_closure ha) hn
      let k : wordGroup F := ⟨ray U, ray_mem ha⟩
      have hk : k ≠ g := fun he => hne U ha (congrArg Subtype.val he)
      obtain ⟨z, hz⟩ := ray_eq.mp (h.representative_ray k).symm
      change U = _ at hz
      rw [hz, scale_val_mul, Matrix.smul_mul, trace_smul]
      exact (congrArg (_ • ·) (h.representative_orthogonal k g hk)).trans (smul_zero _)
    | zero => rw [Matrix.zero_mul, trace_zero]
    | add A B _ _ ha hb => rw [Matrix.add_mul, trace_add, ha, hb, zero_add]
    | smul a A _ ha => rw [Matrix.smul_mul, trace_smul, ha, smul_zero]
  have he := hz (h.representative g).val (hs.symm ▸ Submodule.mem_top)
  unfold V at he
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one, trace_one] at he
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero he

end WordTests
end
end Holant.Measurement
