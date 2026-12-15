import Holant.TraceComplements

/-!
# Projections compatible with the group

On a subspace with finite orbit the average fixes its image, and hence is
a projection. Equivariance holds for all subspaces, including ones with
no complementary candidate, where the empty sum is zero.
-/

noncomputable section
namespace Holant.Visibility
open Classical Module
variable {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {G : Subgroup (W ≃ₗ[ℂ] W)} {U V L : Submodule ℂ W}

def translate (g : G) (L U : Submodule ℂ W) :
    choices G L U ≃ choices G L (move g U) :=
  Equiv.subtypeEquiv (move g).toEquiv fun _ => choices_move g

def cut (Z : choices G L U) : W →ₗ[ℂ] W :=
  U.projection Z.val Z.property.2

omit [FiniteDimensional ℂ W] in
theorem cut_translate (g : G) (Z : choices G L U) (x : W) :
    cut (translate g L U Z) (g.val x) = g.val (cut Z x) := by
  let T := translate g L U Z
  have a : g.val (cut Z x) ∈ move g U :=
    move_mem g (Submodule.projection_apply_mem Z.property.2 x)
  have b : g.val x - g.val (cut Z x) ∈ T.val := by
    rw [← map_sub]
    exact move_mem g (Submodule.sub_projection_mem Z.property.2 x)
  have e := Submodule.projection_apply_of_mem_right T.property.2 b
  rw [map_sub,Submodule.projection_apply_of_mem_left _ a,sub_eq_zero] at e
  exact e

def Minimal.proj (h : Minimal G L) (U : Submodule ℂ W) : W →ₗ[ℂ] W :=
  letI := (h.choice_finite U).fintype
  (Fintype.card (choices G L U) : ℂ)⁻¹ • ∑ Z : choices G L U, cut Z

omit [FiniteDimensional ℂ W] in
theorem Minimal.proj_mem (h : Minimal G L) (U : Submodule ℂ W) (x : W) :
    h.proj U x ∈ U := by
  let := (h.choice_finite U).fintype
  rw [Minimal.proj,LinearMap.smul_apply,LinearMap.sum_apply]
  exact U.smul_mem _ (U.sum_mem fun Z _ => Submodule.projection_apply_mem Z.property.2 x)

theorem Minimal.proj_fix (h : Minimal G L) (s : Simple G)
    (u : (orbit G U).Finite) {x : W} (hx : x ∈ U) : h.proj U x = x := by
  let := (h.choice_finite U).fintype
  let : Nonempty (choices G L U) := (h.choice_exists s u).to_subtype
  have n : (Fintype.card (choices G L U) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have e (Z : choices G L U) : cut Z x = x :=
    Submodule.projection_apply_of_mem_left Z.property.2 hx
  rw [Minimal.proj,LinearMap.smul_apply,LinearMap.sum_apply]
  simp only [e,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ n]

omit [FiniteDimensional ℂ W] in
theorem Minimal.proj_move (h : Minimal G L) (g : G) (U : Submodule ℂ W) (x : W) :
    h.proj (move g U) (g.val x) = g.val (h.proj U x) := by
  let := (h.choice_finite U).fintype
  let := (h.choice_finite (move g U)).fintype
  let e := translate g L U
  rw [Minimal.proj,Minimal.proj,LinearMap.smul_apply,LinearMap.smul_apply,
    map_smul,LinearMap.sum_apply,LinearMap.sum_apply,map_sum,
    ← Fintype.card_congr e,← e.sum_comp (fun Z => cut Z (g.val x))]
  exact congrArg _ (Finset.sum_congr rfl fun Z _ => cut_translate g Z x)

end Holant.Visibility
