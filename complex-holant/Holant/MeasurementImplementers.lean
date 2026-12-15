import Holant.MeasurementAction

/-!
# Lifting a group of conjugations to its implementing rays

Work in the actual subgroup of unitaries whose conjugations and inverse
conjugations are words. A nonzero trace against another implementer makes
their conjugations agree. A spanning family of implementers therefore
already supplies every ray in the group.
-/

namespace Holant.Measurement
open Matrix
open scoped Kronecker
noncomputable section

variable {I D : Type} [Fintype D] [DecidableEq D]

def implementers (F : Set (Super D D)) : Subgroup (RayMatrix D) where
  carrier := {U | (U⁻¹).val = U.valᴴ ∧ conjugation U ∈ Submonoid.closure F ∧
                  conjugation U⁻¹ ∈ Submonoid.closure F}
  one_mem' := by
    rw [Set.mem_ofPred_eq]
    simp only [inv_one, Units.val_one, conjTranspose_one, map_one, and_self, true_and]
    exact (Submonoid.closure F).one_mem
  mul_mem' := by
    rintro U V ⟨hu, hf, hi⟩ ⟨hv, hg, hj⟩
    rw [Set.mem_ofPred_eq]
    rw [_root_.mul_inv_rev, Units.val_mul, Units.val_mul, hu, hv, conjTranspose_mul,
      map_mul, map_mul]
    exact ⟨rfl, (Submonoid.closure F).mul_mem hf hg, (Submonoid.closure F).mul_mem hj hi⟩
  inv_mem' := by
    rintro U ⟨hu, hf, hi⟩
    rw [Set.mem_ofPred_eq]
    rw [inv_inv, hu, conjTranspose_conjTranspose]
    exact ⟨rfl, hi, hf⟩

abbrev implementingGroup (F : Set (Super D D)) := (implementers F).map ray

def gateOf (U : RayMatrix D) : Sq (D × D) := U.val ⊗ₖ (U⁻¹).val

theorem paired_ray {U V : RayMatrix D} (h : ray U = ray V) :
    U.val ⊗ₖ (U⁻¹).val = V.val ⊗ₖ (V⁻¹).val := by
  obtain ⟨z, rfl⟩ := ray_eq.mp h
  rw [scale_val_mul, _root_.mul_inv_rev, ← map_inv, ← (scale_commutes z⁻¹ V⁻¹).eq,
    scale_val_mul, smul_kronecker, kronecker_smul, smul_smul, ← Units.val_mul,
    mul_inv_cancel, Units.val_one, one_smul]

variable [Nonempty D]

theorem scalar_of_conjugation {U : RayMatrix D} {a : ℂ}
    (h : conjugation U = a • (1 : Super D D)) :
    ray U = 1 := by
  have hh (X : Sq D) : U.val * X * (U⁻¹).val = a • X := by
    rw [← conjugation_apply, h, ← asEnd_apply, asEnd_smul, map_one, Module.End.one_apply]
  have ha : a = 1 := by
    apply smul_left_injective ℂ (one_ne_zero : (1 : Sq D) ≠ 0)
    dsimp only
    rw [← hh, Matrix.mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
  obtain ⟨c, hc⟩ := scalar_of_commute_all (M := U.val) (by
    intro X
    have he := hh X
    rw [ha, one_smul] at he
    conv_rhs => lhs; rw [← he]
    rw [Matrix.mul_assoc (U.val * X), ← Units.val_mul, inv_mul_cancel,
      Units.val_one, Matrix.mul_one])
  exact scalar_ray (fun he => U.ne_zero (hc.trans (by rw [he, zero_smul]))) hc

/-- A nonzero test on the implementing unitary is a nonzero test on
the actual conjugation, which is an exposed word. -/
theorem WordTests.implementer_trace {F S : Set (Super D D)} (h : WordTests F S)
    {U : RayMatrix D} (hu : U ∈ implementers F) (hn : ray U ≠ 1) : U.val.trace = 0 := by
  by_contra ht
  have he : (conjugation U).trace ≠ 0 := by
    rw [conjugation_trace, hu.1, trace_conjTranspose]
    exact mul_ne_zero ht (star_ne_zero.mpr ht)
  obtain ⟨c, _, hc⟩ := h.scalar_of_trace hu.2.1 he
  exact hn (scalar_of_conjugation hc)

/-- The rays of a subgroup with vanishing nonidentity traces, when a
specified family of its members spans. -/
theorem projected_system {H : Subgroup (RayMatrix D)} {U : I → RayMatrix D}
    (hzero : ∀ V ∈ H, ray V ≠ 1 → V.val.trace = 0)
    (hu : ∀ i, U i ∈ H)
    (hs : Submodule.span ℂ (Set.range fun i => (U i).val) = ⊤) :
    ∃ (_ : Fintype (H.map ray)) (P : RaySystem (H.map ray) D),
      (∀ g, ray (P.U g) = g.val ∧ P.U g ∈ H) ∧
      (∀ g : H.map ray, ∃ i, ray (U i) = g.val) := by
  have hex (g : H.map ray) : ∃ V ∈ H, ray V = g.val ∧ (g = 1 → V = 1) := by
    by_cases hg : g = 1
    · subst g
      exact ⟨1, H.one_mem, map_one _, fun _ => rfl⟩
    obtain ⟨V, hv, he⟩ := g.property
    exact ⟨V, hv, he, fun h => (hg h).elim⟩
  choose V hv hr hone using hex
  have ho {X Y : RayMatrix D} (hx : X ∈ H) (hy : Y ∈ H) (hn : ray X ≠ ray Y) :
      (X.val * (Y⁻¹).val).trace = 0 := by
    rw [← Units.val_mul]
    apply hzero _ (H.mul_mem hx (H.inv_mem hy))
    rw [map_mul, map_inv]
    exact fun he => hn (mul_inv_eq_one.mp he)
  have hi := orthogonal_independent V (fun g k hn => ho (hv g) (hv k) (by
    rw [hr, hr]
    exact fun he => hn (Subtype.ext he)))
  have : Finite (H.map ray) := hi.finite
  let : Fintype (H.map ray) := Fintype.ofFinite _
  have hspan : Submodule.span ℂ (Set.range fun g => (V g).val) = ⊤ := by
    apply eq_top_iff.mpr
    rw [← hs]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    let g : H.map ray := ⟨ray (U i), U i, hu i, rfl⟩
    obtain ⟨z, hz⟩ := ray_eq.mp (show ray (U i) = ray (V g) from (hr g).symm)
    dsimp only
    rw [hz, scale_val_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
  have hsize := finrank_span_eq_card hi
  rw [hspan, finrank_top, Module.finrank_matrix, Module.finrank_self, mul_one, ← pow_two] at hsize
  have hm (g k : H.map ray) : ∃ z, V g * V k = scale D z * V (g * k) := by
    apply ray_eq.mp
    rw [map_mul, hr, hr, hr]
    rfl
  have ht (g : H.map ray) (hn : g ≠ 1) : (V g).val.trace = 0 :=
    hzero _ (hv _) (by rw [hr]; exact fun he => hn (Subtype.ext he))
  refine ⟨inferInstance, ⟨V, hone 1 rfl, hm, ht, hsize.symm⟩,
    fun g => ⟨hr g, hv g⟩, fun g => ?_⟩
  by_contra! hne
  have hz (X : Matrix D D ℂ) (hx : X ∈ Submodule.span ℂ (Set.range fun i => (U i).val)) :
      (X * ((V g)⁻¹).val).trace = 0 := by
    induction hx using Submodule.span_induction with
    | mem _ he =>
      obtain ⟨i, rfl⟩ := he
      exact ho (hu i) (hv g) (by rw [hr]; exact hne _)
    | zero => rw [Matrix.zero_mul, trace_zero]
    | add X Y _ _ hx hy => rw [Matrix.add_mul, trace_add, hx, hy, zero_add]
    | smul a X _ hx => rw [Matrix.smul_mul, trace_smul, hx, smul_zero]
  have he := hz (V g).val (hs.symm ▸ Submodule.mem_top)
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one, trace_one] at he
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero he

end
end Holant.Measurement
