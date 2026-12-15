import Holant.SignedHolant

/-!
# The classification depends on a set of tables

Removing duplicate names or reordering the list does not change a
criterion. The two coefficient fields agree when all orientations of
ordinary signatures are put on the signed menu.
-/

open Matrix
noncomputable section
namespace Holant
open Classical Layout Layout.Compression Replica Tower

variable {X E : Type} [Fintype X] [Fintype E] {k : Subfield ℂ}
    {Γ Δ Ω : Menu} {ps qs rs : List Tower.Port} {d n : ℕ}

namespace Menu

theorem over_set (g : ∀ t, t ∈ Γ ↔ t ∈ Δ) : Γ.over k ↔ Δ.over k :=
  ⟨fun h t m => h t ((g t).mpr m),fun h t m => h t ((g t).mp m)⟩

theorem coefficients_set (g : ∀ t, t ∈ Γ ↔ t ∈ Δ) : coefficients Γ = coefficients Δ := by
  suffices field Γ = field Δ from congrArg relativeField this
  unfold field
  apply congrArg sInf
  exact Set.ext fun _ => and_congr_left' (over_set g)

theorem reorder (h : Γ.over k) (s : Δ ⊆ Γ) : Reach k Γ Δ :=
  (Reach.start h).wire (fun _ m => Draw.named (s m))

theorem obstruction_set (g : ∀ t, t ∈ Γ ↔ t ∈ Δ) :
    Obstruction k Γ ↔ Obstruction k Δ := by
  constructor
  · rintro ⟨Ω,e,t⟩
    have hg : Γ.over k := by
      clear t
      induction e with
      | start h => exact h
      | next _ _ _ ih => exact ih
    exact ⟨Ω,(reorder ((over_set g).mp hg) (fun _ m => (g _).mp m)).trans e,t⟩
  rintro ⟨Ω,e,t⟩
  have hg : Δ.over k := by
    clear t
    induction e with
    | start h => exact h
    | next _ _ _ ih => exact ih
  exact ⟨Ω,(reorder ((over_set g).mpr hg) (fun _ m => (g _).mpr m)).trans e,t⟩

theorem criterion_set (g : ∀ t, t ∈ Γ ↔ t ∈ Δ) :
    (Obstruction (coefficients Γ) Γ ↔ Obstruction (coefficients Δ) Δ) ∧
    (PositiveBlocks (coefficients Γ) Γ ↔ PositiveBlocks (coefficients Δ) Δ) ∧
    (ThreeGroups (coefficients Γ) Γ ↔ ThreeGroups (coefficients Δ) Δ) := by
  rw [coefficients_set g]
  have e := obstruction_set (k := coefficients Δ) g
  refine ⟨e,?_,?_⟩
  · rw [← noQ_iff_blocks,← noQ_iff_blocks,← no_obstruction,← no_obstruction,e]
  rw [← noQ_iff_threeGroups,← noQ_iff_threeGroups,← no_obstruction,← no_obstruction,e]

end Menu

namespace Signature
variable {I : Type} [Finite I] [Nonempty I] (F : Finset (Signature I))

theorem field_initial : Menu.field (initial F) = ground F := by
  apply le_antisymm
  · apply sInf_le
    exact ⟨initial_over (fun f m i =>
      Subfield.subset_closure (Or.inl (Or.inr ⟨f,m,i,rfl⟩))),
      Subfield.subset_closure (Or.inl (Or.inl rfl)),inferInstance⟩
  apply Subfield.closure_le.mpr
  have h : generators F ⊆ (Menu.field (initial F) : Set ℂ) := by
    intro z hz
    refine Subfield.mem_sInf.mpr fun k a => ?_
    rcases hz with rfl|⟨f,m,i,rfl⟩
    · exact a.2.1
    exact a.1 _ (mem_initial m (fun _ => true)) i
  rintro _ (g|⟨z,g,rfl⟩)
  · exact h g
  exact ConjField.closed (k := Menu.field (initial F)) (h g)

theorem coefficients_initial : Menu.coefficients (initial F) = coefficients F :=
  congrArg relativeField (field_initial F)

end Signature
end Holant
