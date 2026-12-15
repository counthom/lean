import Holant.Replay
import Holant.Tagged

/-!
# Closed evaluations before and after reduction

Keep the wiring fixed, including the choice of a particular occurrence
of a name in the list. Every closed evaluation is unchanged. This works
for arbitrary finite diagrams, hence for any fixed sheet count.
-/

open Matrix
noncomputable section
namespace Holant.Replica
open Classical

variable {Γ : Menu} {k : Subfield ℂ} {A : Type} {a : Bundle A} {x : A → ℂ}
  {v : Values Γ} {F G : Values Γ → A → ℂ}

theorem source_replay (h : Draw k Γ a x) : Replayable k Γ (initial Γ) a x :=
  replay (by simpa using h)

theorem Replay.equal (h : Replay k Γ a F) (g : Replay k Γ a G) (hv : inOrbitClosure Γ v)
    (he : F (initial Γ) = G (initial Γ)) : F v = G v := by
  funext i
  apply (h.poly i).equal (g.poly i) hv
  rintro _ ⟨f,rfl⟩
  exact congrFun ((h.equiv f).trans (by rw [he,← g.equiv]; rfl)) i

theorem Replay.zero (h : Replay k Γ a F) (hv : inOrbitClosure Γ v)
    (he : F (initial Γ) = 0) : F v = 0 := by
  funext i
  apply (h.poly i).zero hv
  rintro _ ⟨f,rfl⟩
  change F (moved Γ f) i = 0
  rw [h.equiv,he]
  let := @Fintype.ofFinite _ a.finite
  rw [Change.run_eq,mulVec_zero]
  rfl

theorem Replay.closed {u : Values Γ → Unit → ℂ} (h : Replay k Γ .empty u)
    (hv : inOrbitClosure Γ v) : u v = u (initial Γ) := by
  funext i
  apply (h.poly i).equal (PolyFn.const _ _) hv
  rintro _ ⟨f,rfl⟩
  exact congrFun ((h.equiv f).trans (f.scalar _)) i

theorem Replay.trace [Fintype A] {u : Values Γ → A × A → ℂ}
    (h : Replay k Γ (a ⊙ₕ a.dual) u) (hv : inOrbitClosure Γ v) :
    (square (u v)).trace = (square (u (initial Γ))).trace := by
  let f (z : Values Γ) := ∑ i, u z (i,i)
  have hp : PolyFn (coords Γ) f := PolyFn.sum
    (v := fun (z : Values Γ) i => u z (i,i)) (fun _ => h.poly _)
  apply hp.equal (.const _ _) hv
  rintro _ ⟨g,rfl⟩
  change (square (u (moved Γ g))).trace = _
  rw [h.equiv]
  let X := square (u (initial Γ))
  change (square (g.run (a ⊙ₕ a.dual) (fun z => X z.1 z.2))).trace = X.trace
  rw [g.mat]
  change (g.matrix a * X * (g.matrix a.dual)ᵀ).trace = _
  rw [trace_mul_comm,← Matrix.mul_assoc,g.cancel,Matrix.one_mul]

def SameClosed (k : Subfield ℂ) (Γ : Menu) (v : Values Γ) : Prop :=
  (∀ F, Replay k Γ .empty F → F v = F (initial Γ)) ∧
  ∀ c, Draw k Γ .empty c ↔ Draw k (changed Γ v) .empty c

theorem preserve_closed (k : Subfield ℂ) (hv : inOrbitClosure Γ v) : SameClosed k Γ v := by
  refine ⟨fun _ h => h.closed hv,fun c => ⟨fun h => ?_,fun h => ?_⟩⟩
  · obtain ⟨F,hF,rfl⟩ := source_replay h
    rw [← hF.closed hv]
    exact hF.draw v
  obtain ⟨F,hF,rfl⟩ := replay h
  rw [hF.closed hv]
  exact hF.source

theorem Tagged.covers [IsAlgClosed k] [ConjField k] (h : Tagged Γ) (hg : Γ.over k) :
    ∃ v : Values Γ, inOrbitClosure Γ v ∧ Reach k Γ (Holant.changed Γ v) ∧
      SameClosed k Γ v ∧ StableCones k (Holant.changed Γ v) := by
  obtain ⟨v,hv,hr,_,_,hs⟩ := h.representative hg
  exact ⟨v,hv,hr,preserve_closed k hv,hs⟩

end Holant.Replica
