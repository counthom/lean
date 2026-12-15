import Holant.MatrixClosure

/-!
# Subspaces with finite orbit under a linear group

This proof works for an infinite group. On an irreducible space,
the translates of one minimal nonzero finite-orbit subspace span.
-/

noncomputable section
namespace Holant.Visibility
open Classical Module
variable {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {G : Subgroup (W ≃ₗ[ℂ] W)} {U V L : Submodule ℂ W}

abbrev move (g : G) := Submodule.orderIsoMapComap (g.val : W ≃ₗ[ℂ] W)

def orbit (G : Subgroup (W ≃ₗ[ℂ] W)) (U : Submodule ℂ W) :=
  Set.range fun g : G => move g U

def Simple (G : Subgroup (W ≃ₗ[ℂ] W)) : Prop :=
  ∀ U : Submodule ℂ W, (∀ g : G, move g U ≤ U) → U = ⊥ ∨ U = ⊤

omit [FiniteDimensional ℂ W] in
theorem move_mul (g h : G) (U : Submodule ℂ W) : move g (move h U) = move (g*h) U :=
  (Submodule.map_comp h.val.toLinearMap g.val.toLinearMap U).symm

omit [FiniteDimensional ℂ W] in
theorem move_one (G : Subgroup (W ≃ₗ[ℂ] W)) (U : Submodule ℂ W) : move (1 : G) U = U :=
  Submodule.map_id U

omit [FiniteDimensional ℂ W] in
theorem move_mem (g : G) {x : W} (h : x ∈ U) : g.val x ∈ move g U := ⟨x,h,rfl⟩

omit [FiniteDimensional ℂ W] in
theorem orbit_move (g : G) (U : Submodule ℂ W) : orbit G (move g U) = orbit G U := by
  ext V
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨h*g,(move_mul _ _ _).symm⟩
  rintro ⟨h,rfl⟩
  exact ⟨h * g⁻¹,by dsimp only; rw [move_mul,inv_mul_cancel_right]⟩

omit [FiniteDimensional ℂ W] in
theorem orbit_invariant (g : G) (U : Submodule ℂ W) :
    move g '' orbit G U = orbit G U := by
  ext V
  constructor
  · rintro ⟨_,⟨h,rfl⟩,rfl⟩
    exact ⟨g*h,(move_mul _ _ _).symm⟩
  rintro ⟨h,rfl⟩
  exact ⟨_,⟨g⁻¹*h,rfl⟩,by rw [move_mul,mul_inv_cancel_left]⟩

omit [FiniteDimensional ℂ W] in
theorem orbit_inf (h : (orbit G U).Finite) (l : (orbit G V).Finite) :
    (orbit G (U ⊓ V)).Finite :=
  (h.image2 (· ⊓ ·) l).subset (by
    rintro _ ⟨g,rfl⟩
    exact ⟨_,⟨g,rfl⟩,_,⟨g,rfl⟩,((move g).map_inf U V).symm⟩)

omit [FiniteDimensional ℂ W] in
theorem orbit_sup (h : (orbit G U).Finite) (l : (orbit G V).Finite) :
    (orbit G (U ⊔ V)).Finite :=
  (h.image2 (· ⊔ ·) l).subset (by
    rintro _ ⟨g,rfl⟩
    exact ⟨_,⟨g,rfl⟩,_,⟨g,rfl⟩,((move g).map_sup U V).symm⟩)

omit [FiniteDimensional ℂ W] in
theorem orbit_span (s : Simple G) (h : L ≠ ⊥) : sSup (orbit G L) = ⊤ := by
  have r := s (sSup (orbit G L)) (fun g => by rw [OrderIso.map_sSup, ← sSup_image,orbit_invariant])
  exact r.resolve_left fun z => h (le_bot_iff.mp
    ((le_sSup (s := orbit G L) (a := L) ⟨1,move_one _ _⟩).trans_eq z))

def Minimal (G : Subgroup (W ≃ₗ[ℂ] W)) (L : Submodule ℂ W) :=
  L ≠ ⊥ ∧ (orbit G L).Finite ∧ ∀ U, U ≠ ⊥ → (orbit G U).Finite → finrank ℂ L ≤ finrank ℂ U

omit [FiniteDimensional ℂ W] in
theorem minimal_exists [Nontrivial W] (G : Subgroup (W ≃ₗ[ℂ] W)) :
    ∃ L, Minimal G L := by
  have e : ∃ n : ℕ, ∃ U, U ≠ ⊥ ∧ (orbit G U).Finite ∧ finrank ℂ U = n := by
    refine ⟨_,⊤,top_ne_bot,?_,rfl⟩
    exact (Set.finite_singleton _).subset (by rintro _ ⟨g,rfl⟩; exact (move g).map_top)
  obtain ⟨L,h,z,t⟩ := Nat.find_spec e
  exact ⟨L,h,z,fun U u i => t.trans_le (Nat.find_min' e ⟨U,u,i,rfl⟩)⟩

theorem Minimal.simple (h : Minimal G L) (g : G) (u : (orbit G U).Finite)
    (n : ¬ move g L ≤ U) : Disjoint U (move g L) := by
  rw [disjoint_iff]
  by_contra v
  have f : (orbit G (move g L)).Finite := by rw [orbit_move]; exact h.2.1
  have r := h.2.2 _ v (orbit_inf u f)
  have e : finrank ℂ L = finrank ℂ (move g L) := (g.val.submoduleMap L).finrank_eq
  exact n ((Submodule.eq_of_le_of_finrank_le inf_le_right (e.ge.trans r)) ▸ inf_le_left)

end Holant.Visibility
