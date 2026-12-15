import Holant.GateRank

/-!
# State every test using just the final named list

The last wiring can forget unused names. The tensor and its reversed
conjugate must come from the same derivation, even after this last step.
-/

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Holant
open Classical

variable {A B C I : Type} {k : Subfield ℂ} {Γ Λ : Menu}

def FinalBlocks (k : Subfield ℂ) (Λ : Menu) : Prop :=
  ∀ {A B : Type} [Fintype A] [Fintype B] (a : Bundle A) (b : Bundle B)
    (H : Sq (A × B)), FreshReach k Λ [arrow (a ⊙ₕ b) (a ⊙ₕ b) H] →
      H.PosSemidef → BlockForm H

def conjugatePair (a : Bundle A) (b : Bundle B) (c : Bundle C) (F : Matrix (A × B) C ℂ) :
    Menu :=
  [tab ((a ⊙ₕ b) ⊙ₕ c) (fun i => F i.1 i.2),
    tab ((a ⊙ₕ b) ⊙ₕ c).dual (fun i => star (F i.1 i.2))]

def FinalTriangles (k : Subfield ℂ) (Λ : Menu) : Prop :=
  ∀ {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (a : Bundle A) (b : Bundle B) (c : Bundle C) (F : Matrix (A × B) C ℂ),
    FreshReach k Λ (conjugatePair a b c F) → Triangle F

theorem final_blocks : FinalBlocks k Λ ↔ PositiveBlocks k Λ := by
  constructor
  · intro h Γ g A B _ _ a b H hd
    obtain ⟨σ,t⟩ := g.gate hd
    exact h _ _ H t
  intro h A B _ _ a b H g
  exact h g.reach a b H (Has.named List.mem_cons_self)

theorem final_triangles : FinalTriangles k Λ ↔ ThreeGroups k Λ := by
  constructor
  · intro h Γ g A B C _ _ _ a b c F d e
    have t : Reach k Λ (conjugatePair a b c F) := by
      refine g.wire ?_
      intro t m
      rcases List.mem_cons.mp m with rfl|m
      · exact d
      obtain rfl := List.mem_singleton.mp m
      exact e
    obtain ⟨σ,l⟩ := t.freshen
    apply h (a.rename σ) (b.rename σ) (c.rename σ) F
    simpa only [Menu.retag,List.map_cons,List.map_nil,conjugatePair,Table.retag,tab,
      Bundle.rename,Bundle.rename_dual] using l
  intro h A B C _ _ _ a b c F g
  exact h g.reach a b c F (.named List.mem_cons_self)
    (.named (List.mem_cons_of_mem _ List.mem_cons_self))

theorem final_criteria [IsAlgClosed k] (Λ : Menu) :
    (¬RankObstruction k Λ ↔ FinalBlocks k Λ) ∧
    (¬RankObstruction k Λ ↔ FinalTriangles k Λ) := by
  rw [rank_obstruction,final_blocks,final_triangles,no_obstruction]
  exact ⟨noQ_iff_blocks,noQ_iff_threeGroups⟩

end Holant
