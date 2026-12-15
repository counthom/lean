import Holant.Measurement

/-!
# The two resolutions in Corollary 12.6

The equally oriented projections commute with simultaneous powers of the
representatives. The mixed orientation is modeled on the space of matrices
itself and resolves conjugation into its eigenlines.
-/

namespace Holant.Measurement.RaySystem
open Matrix
noncomputable section

variable {G D : Type*} [CommGroup G] [Fintype G] [Fintype D] [DecidableEq D]
  (P : RaySystem G D)

theorem action_commute {J : Type*} [Fintype J] [DecidableEq J] {q : ℕ}
    {v : J → J ⊕ J → ℤ} (hv : IntegerRows q v) (t : J → G) (h : G) :
    Commute (P.action v t) (tensor (fun _ : J ⊕ J => (P.U h).val)) := by
  have he : powered (fun _ : J ⊕ J => (1 : ℤ)) (P.U h) =
      tensor (fun _ : J ⊕ J => (P.U h).val) := by
    simp only [powered, zpow_one]
  rw [← he]
  apply Commute.list_prod_left
  intro X hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  apply powered_commute (P.twist (t i) h)
  simp only [dotProduct, mul_one, hv.total, zpow_zero]

theorem measurement_commute {J : Type*} [Fintype J] [DecidableEq J] {q : ℕ}
    {v : J → J ⊕ J → ℤ} (hv : IntegerRows q v) (s : J → G) (h : G) :
    Commute (P.measurement v s) (tensor (fun _ : J ⊕ J => (P.U h).val)) := by
  rw [commute_iff_eq, measurement, Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul,
    Matrix.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [Matrix.smul_mul, Matrix.mul_smul, (P.action_commute hv t h).eq]

/-- On one copy and its dual use the trace form to project onto the ray g. -/
def mixed (g : G) : Module.End ℂ (Matrix D D ℂ) where
  toFun X := ((((P.U g)⁻¹).val * X).trace / Fintype.card D) • (P.U g).val
  map_add' X Y := by rw [Matrix.mul_add, trace_add, add_div, add_smul]
  map_smul' c X := by
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul, mul_div_assoc, mul_smul]
    rfl

def conjugate (g : G) : Module.End ℂ (Matrix D D ℂ) where
  toFun X := (P.U g).val * X * ((P.U g)⁻¹).val
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

variable [Nonempty D]

theorem mixed_same (g : G) : P.mixed g (P.U g).val = (P.U g).val := by
  have hd : (Fintype.card D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  change ((((P.U g)⁻¹).val * (P.U g).val).trace / Fintype.card D) • (P.U g).val = _
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one, trace_one, div_self hd, one_smul]

omit [Nonempty D] in
theorem mixed_other {g h : G} (hne : g ≠ h) : P.mixed g (P.U h).val = 0 := by
  change ((((P.U g)⁻¹).val * (P.U h).val).trace / Fintype.card D) • (P.U g).val = _
  rw [trace_mul_comm, P.trace_orthogonal (Ne.symm hne), zero_div, zero_smul]

theorem mixed_range (g : G) :
    (P.mixed g).range = Submodule.span ℂ {(P.U g).val} := by
  apply le_antisymm
  · rintro _ ⟨X, rfl⟩
    exact Submodule.mem_span_singleton.mpr
      ⟨(((P.U g)⁻¹).val * X).trace / (Fintype.card D : ℂ), rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ rfl
    exact ⟨_, P.mixed_same g⟩

theorem mixed_rank (g : G) : Module.finrank ℂ (P.mixed g).range = 1 := by
  rw [P.mixed_range]
  exact finrank_span_singleton (P.U g).isUnit.ne_zero

include P in
theorem end_ext {X Y : Module.End ℂ (Matrix D D ℂ)}
    (h : ∀ g, X (P.U g).val = Y (P.U g).val) : X = Y := by
  apply LinearMap.ext
  intro M
  have hm : M ∈ Submodule.span ℂ (Set.range fun g => (P.U g).val) :=
    P.spans.symm ▸ Submodule.mem_top
  induction hm using Submodule.span_induction with
  | mem _ he => obtain ⟨g, rfl⟩ := he; exact h g
  | zero => rw [map_zero, map_zero]
  | add M N _ _ hm hn => rw [map_add, map_add, hm, hn]
  | smul c M _ hm => rw [map_smul, map_smul, hm]

theorem mixed_idempotent (g : G) : IsIdempotentElem (P.mixed g) := by
  apply P.end_ext
  intro h
  change P.mixed g (P.mixed g (P.U h).val) = P.mixed g (P.U h).val
  by_cases he : g = h
  · subst h; simp only [P.mixed_same]
  · rw [P.mixed_other he, map_zero]

theorem mixed_disjoint {g h : G} (hne : g ≠ h) : P.mixed g * P.mixed h = 0 := by
  apply P.end_ext
  intro x
  change P.mixed g (P.mixed h (P.U x).val) = 0
  by_cases he : h = x
  · subst x; rw [P.mixed_same, P.mixed_other hne]
  · rw [P.mixed_other he, map_zero]

theorem mixed_sum (a : G → ℂ) (h : G) :
    (∑ g, a g • P.mixed g : Module.End ℂ (Matrix D D ℂ)) (P.U h).val =
      a h • (P.U h).val := by
  rw [LinearMap.sum_apply, Finset.sum_eq_single h]
  · rw [LinearMap.smul_apply, P.mixed_same]
  · intro j _ hj
    rw [LinearMap.smul_apply, P.mixed_other hj, smul_zero]
  · simp

theorem mixed_complete : ∑ g, P.mixed g = 1 := by
  apply P.end_ext
  intro h
  simpa only [one_smul, Module.End.one_apply] using P.mixed_sum (fun _ => 1) h

theorem conjugate_expansion (h : G) :
    P.conjugate h = ∑ g, (P.omega h g : ℂ) • P.mixed g := by
  apply P.end_ext
  intro g
  rw [P.mixed_sum]
  change (P.U h).val * (P.U g).val * ((P.U h)⁻¹).val = _
  rw [← Units.val_mul, ← Units.val_mul, P.twist, mul_assoc, mul_inv_cancel_right,
    scale_val_mul]

end
end Holant.Measurement.RaySystem
