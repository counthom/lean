import Holant.TaggedBalance
import Holant.Representative

/-!
# Tagged bases and projective adjoints

When every site has at most one incidence of each sign, one coordinate
step over the coefficient field suffices for stable diagram cones.
-/

noncomputable section
namespace Holant.Replica
open Classical

variable {Γ : Menu} {k : Subfield ℂ}

theorem changed_marks (v : Values Γ) : marks (changed Γ v) = marks Γ := by
  unfold marks
  conv_rhs => arg 2; rw [← List.ofFn_get Γ]
  rw [List.flatMap_def,List.flatMap_def]
  simp only [changed,List.map_ofFn]
  rfl

theorem Tagged.changed (h : Tagged Γ) (v : Values Γ) : Tagged (Holant.changed Γ v) := by
  unfold Tagged
  rw [changed_marks]
  exact h

theorem Tagged.representative [IsAlgClosed k] [ConjField k] (h : Tagged Γ) (hg : Γ.over k) :
    ∃ v : Values Γ, inOrbitClosure Γ v ∧ Reach k Γ (Holant.changed Γ v) ∧
      BalancedList (Holant.changed Γ v) ∧ AllBalanced (Holant.changed Γ v) ∧
      StableCones k (Holant.changed Γ v) := by
  obtain ⟨v,hv,ho,hb⟩ := balanced_representative hg
  have ha := (h.changed v).all hb
  exact ⟨v,hv,(Reach.start hg).next (.coordinates v hv) ho,hb,ha,typed_replica ha k⟩

end Holant.Replica
