import Holant.TraceOrbits

/-!
# A finite equivariant supply of complements

Restrict the choice to sums of translates of a single minimal subspace.
The available complements then form finite sets even over the complex numbers.
-/

noncomputable section
namespace Holant.Visibility
open Classical Module
variable {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {G : Subgroup (W ≃ₗ[ℂ] W)} {U V L : Submodule ℂ W}

def candidates (G : Subgroup (W ≃ₗ[ℂ] W)) (L : Submodule ℂ W) :=
  sSup '' 𝒫 (orbit G L)

def choices (G : Subgroup (W ≃ₗ[ℂ] W)) (L U : Submodule ℂ W) :=
  {Z ∈ candidates G L | IsCompl U Z}

omit [FiniteDimensional ℂ W] in
theorem move_candidate (g : G) (h : V ∈ candidates G L) :
    move g V ∈ candidates G L := by
  obtain ⟨A,hA,rfl⟩ := h
  refine ⟨move g '' A,?_,by rw [OrderIso.map_sSup, sSup_image]⟩
  change move g '' A ⊆ orbit G L
  exact (Set.image_mono hA).trans_eq (orbit_invariant g L)

omit [FiniteDimensional ℂ W] in
theorem choices_move (g : G) :
    V ∈ choices G L U ↔ move g V ∈ choices G L (move g U) := by
  constructor
  · intro h
    exact ⟨move_candidate g h.1,(move g).isCompl_iff.mp h.2⟩
  intro h
  have t := move_candidate g⁻¹ h.1
  rw [move_mul,inv_mul_cancel,move_one] at t
  exact ⟨t,(move g).isCompl_iff.mpr h.2⟩

omit [FiniteDimensional ℂ W] in
theorem Minimal.finite (h : Minimal G L) : (candidates G L).Finite :=
  h.2.1.powerset.image _

omit [FiniteDimensional ℂ W] in
theorem Minimal.choice_finite (h : Minimal G L) (U : Submodule ℂ W) :
    (choices G L U).Finite :=
  h.finite.sep _

theorem Minimal.choice_exists (h : Minimal G L) (s : Simple G)
    (u : (orbit G U).Finite) : (choices G L U).Nonempty := by
  have f := h.finite.sep (fun V => Disjoint U V)
  obtain ⟨Z,⟨z,d⟩,m⟩ := f.exists_maximalFor id _
    ⟨⊥,⟨∅,Set.empty_subset _,sSup_empty⟩,disjoint_bot_right⟩
  refine ⟨Z,z,d,codisjoint_iff.mpr ?_⟩
  apply top_unique
  rw [← orbit_span s h.1]
  apply sSup_le
  rintro _ ⟨g,rfl⟩
  by_contra l
  have fZ : (orbit G Z).Finite :=
    h.finite.subset (by rintro _ ⟨a,rfl⟩; exact move_candidate a z)
  have dn := d.disjoint_sup_right_of_disjoint_sup_left
    (h.simple g (orbit_sup u fZ) l)
  have c : Z ⊔ move g L ∈ candidates G L := by
    obtain ⟨A,hA,rfl⟩ := z
    exact ⟨insert (move g L) A,Set.insert_subset ⟨g,rfl⟩ hA,by rw [sSup_insert,sup_comm]⟩
  exact l (le_sup_right.trans ((m ⟨c,dn⟩ le_sup_left).trans le_sup_right))

end Holant.Visibility
