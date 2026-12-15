import Holant.BalanceField

/-!
# A single legal representative with separation on every boundary

The coefficient field is closed under conjugation and algebraically
closed. No algebraicity over the rationals is required.
-/

open Matrix
noncomputable section
namespace Holant.Replica
open Classical

variable {k : Subfield ℂ} {Γ : Menu} {v : Values Γ}

theorem changed_over (h : ∀ i j, v i j ∈ k) : (changed Γ v).over k := by
  intro t ht
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
  exact h i

variable [IsAlgClosed k] [ConjField k]

theorem balanced_representative (hg : Γ.over k) :
    ∃ w : Values Γ, inOrbitClosure Γ w ∧ (changed Γ w).over k ∧ BalancedList (changed Γ w) := by
  obtain ⟨v,hv,_,hb⟩ := numerical_minimum Γ
  obtain ⟨J,z,s,hs⟩ := star_specialize k (fun i : Positions Γ => v i.1 i.2)
  choose y hy using hs
  let w : Values Γ := fun i j => y ⟨i,j⟩
  have hw : (changed Γ w).over k := changed_over fun i j => (hy ⟨i,j⟩).1.mem
  exact ⟨w,orbit_specialize hg hv (s := s) (fun i j => (hy ⟨i,j⟩).1),hw,
    hb.specialize hw (s := s) (fun i j => hy ⟨i,j⟩)⟩

theorem reach_balanced (hg : Γ.over k) : ∃ Δ, Reach k Γ Δ ∧ BalancedList Δ := by
  obtain ⟨w,hw,ho,hb⟩ := balanced_representative hg
  exact ⟨_,(Reach.start hg).next (.coordinates w hw) ho,hb⟩

theorem reach_separating (hg : Γ.over k) :
    ∃ Δ, Reach k Γ Δ ∧
      ∀ (A : Type) [Fintype A] (a : Bundle A) (X : Sq A), X ∈ operators k Δ a →
        (∀ T, Has k Δ a T → (T * X).trace = 0) → X = 0 := by
  obtain ⟨Δ,h,hb⟩ := reach_balanced hg
  exact ⟨Δ,h,fun _ _ _ _ => hb.separate⟩

end Holant.Replica
