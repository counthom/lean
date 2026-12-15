import Holant.IndexedMinimum
import Holant.OrbitOperators

/-!
# Replaying contractions of a family with named entries in an orbit limit
-/

open Matrix
noncomputable section
namespace Holant.Layout
open Classical Replica

variable {I : Type} [Fintype I] {U : I → Type} {u : ∀ i, Bundle (U i)} {x y : Tensors U}

def named (u : ∀ i, Bundle (U i)) (x : Tensors U) := listed (fun i => tab (u i) (x i))

def Follows (u : ∀ i, Bundle (U i)) (x y : Tensors U) (v : Values (named u x)) : Prop :=
  inOrbitClosure (named u x) v ∧ changed (named u x) v ⊆ named u y ∧
  ∀ i, ∃ F, Replay ⊤ (named u x) (u i) F ∧ F (initial (named u x)) = x i ∧ F v = y i

theorem following {t : Table} (ht : t ∈ named u x) :
    ∃ f : Tensors U → t.ι → ℂ, f x = t.val ∧
      (∀ j, PolyFn cells (fun z => f z j)) ∧ (∀ z, tab t.slots (f z) ∈ named u z) ∧
      ∀ g, f (actOn u x g) = g.apply t := by
  obtain ⟨i,rfl⟩ := mem_listed.mp ht
  exact ⟨fun z => z i,rfl,fun j => PolyFn.var cells ⟨i,j⟩,
    fun z => mem_listed.mpr ⟨i,rfl⟩,fun _ => rfl⟩

theorem InOrbit.replay (h : InOrbit u x y) : ∃ v, Follows u x y v := by
  let Γ := named u x
  choose f e p r g using fun i : Fin Γ.length => following (u := u) (x := x) (List.get_mem Γ i)
  let v (z : Tensors U) : Values Γ := fun i => f i z
  have he (m : Change) : v (actOn u x m) = moved Γ m := funext fun i => g i m
  have hp : Residual.PolynomialMap cells (coords Γ) v := fun i => p _ _
  refine ⟨v y,zClosure_map (F := v) hp h ?_,?_,fun i => ?_⟩
  · rintro _ ⟨m,rfl⟩
    exact mem_zClosure ⟨m,(he m).symm⟩
  · intro t ht
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ht
    exact r j y
  have ht : Draw ⊤ Γ (u i) (x i) := .named (mem_listed.mpr ⟨i,rfl⟩)
  obtain ⟨F,hF,hx⟩ := source_replay ht
  refine ⟨F,hF,hx,?_⟩
  funext j
  have hm : PolyFn cells (fun z => F (v z) j) :=
    poly_compose (d := id) (G := F) hp hF.poly j
  apply hm.equal (PolyFn.var cells ⟨i,j⟩) h
  rintro _ ⟨m,rfl⟩
  rw [he,hF.equiv,hx]
  rfl

end Holant.Layout

namespace Holant.Replica.Replay

variable {A B I : Type} {Γ : Menu} {k : Subfield ℂ} {a : Bundle A} {b : Bundle B}

theorem perm {F : Values Γ → A → ℂ} {e : A ≃ B} (h : Replay k Γ a F) (p : a.Perm b e) :
    Replay k Γ b (fun w j => F w (e.symm j)) :=
  ⟨fun w => .perm p (h.draw w),fun _ => h.poly _,fun g => by rw [h.equiv,g.perm p]⟩

theorem join [Fintype I] {i : Bundle I} {F : Values Γ → A × I → ℂ} {G : Values Γ → I × B → ℂ}
    (h : Replay k Γ (a ⊙ₕ i.dual) F) (r : Replay k Γ (i ⊙ₕ b) G) :
    Replay k Γ (a ⊙ₕ b) (fun w x => ∑ j : I, F w (x.1,j) * G w (j,x.2)) := by
  refine ⟨fun w => .join (h.draw w) (r.draw w),fun x => ?_,fun g => ?_⟩
  · exact PolyFn.sum (v := fun (w : Values Γ) j => F w (x.1,j) * G w (j,x.2))
      (fun _ => (h.poly _).mul (r.poly _))
  rw [h.equiv,r.equiv,g.join]

end Holant.Replica.Replay
