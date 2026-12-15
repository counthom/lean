import Holant.Projective
import Holant.SpanCalculus

/-!
# Signed diagrams at projective closure points

Independent arguments may be repeated after applying the multilinear
operations. No operation here names an arbitrary point of a cone.
-/

open Matrix
noncomputable section
namespace Holant.Replica
open Classical

variable {Γ : Menu} {A B I : Type} {a : Bundle A} {b : Bundle B} {i : Bundle I}
  {x : A → ℂ} {y : B → ℂ} {k : Subfield ℂ}

def InCone (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) (x : A → ℂ) : Prop :=
  x ∈ Cone {y | Draw k Γ a y}

theorem actual (h : Draw k Γ a x) : InCone k Γ a x := Cone.actual h

namespace InCone

theorem zero (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) : InCone k Γ a 0 := Cone.zero _

theorem scale (h : InCone k Γ a x) (c : ℂ) : InCone k Γ a (c • x) := Cone.scale h c

theorem transfer (h : InCone k Γ a x) (F : (A → ℂ) → B → ℂ)
    (hp : ∀ i, PolyFn id (fun x => F x i)) (h₀ : F 0 = 0)
    (hs : ∀ y (z : ℂ), F (z • y) = z • F y)
    (hf : ∀ y, Draw k Γ a y → InCone k Γ b (F y)) :
    InCone k Γ b (F x) := Cone.map (F := F)
      (S := {y | Draw k Γ a y}) (T := {y | Draw k Γ b y}) h hp h₀ hs hf

theorem pair (h : InCone k Γ a x) (g : InCone k Γ b y) :
    InCone k Γ (a ⊙ₕ b) (fun z => x z.1 * y z.2) := by
  refine h.transfer (b := a ⊙ₕ b) (fun u z => u z.1 * y z.2)
    (fun z => (PolyFn.var id z.1).mul (.const _ _))
    (by funext z; simp) (fun u c => by funext z; simp [mul_assoc]) ?_
  intro u hu
  refine g.transfer (b := a ⊙ₕ b) (fun v z => u z.1 * v z.2)
    (fun z => (PolyFn.const id _).mul (.var _ z.2))
    (by funext z; simp) (fun v c => by funext z; simp [mul_left_comm]) ?_
  exact fun _ hv => actual (.pair hu hv)

theorem perm {e : A ≃ B} (h : InCone k Γ a x) (p : a.Perm b e) :
    InCone k Γ b (fun j => x (e.symm j)) :=
  h.transfer (fun u j => u (e.symm j)) (fun j => PolyFn.var id (e.symm j))
    rfl (fun _ _ => rfl) (fun _ hu => actual (.perm p hu))

theorem trace [Fintype I] {v : A × I × I → ℂ} (h : InCone k Γ (a ⊙ₕ i ⊙ₕ i.dual) v) :
    InCone k Γ a (fun z => ∑ j, v (z,j,j)) := by
  refine h.transfer (b := a) (fun u z => ∑ j : I, u (z,j,j)) ?_
    (by funext z; simp) (fun u c => by funext z; simp [Finset.mul_sum])
    (fun _ hu => actual (.trace hu))
  intro z
  exact PolyFn.sum (v := fun (u : A × I × I → ℂ) (j : I) => u (z,j,j))
    (fun _ => PolyFn.var id _)

theorem join [Fintype I] {v : A × I → ℂ} {w : I × B → ℂ}
    (h : InCone k Γ (a ⊙ₕ i.dual) v) (g : InCone k Γ (i ⊙ₕ b) w) :
    InCone k Γ (a ⊙ₕ b) (fun z => ∑ j, v (z.1,j) * w (j,z.2)) := by
  have e := (Bundle.Perm.assoc a i.dual (b ⊙ₕ i)).trans
    ((Bundle.Perm.prod (.refl a) (((Bundle.Perm.assoc i.dual b i).symm.trans
      (.prod (.comm i.dual b) (.refl i))).trans (.assoc b i.dual i))).trans
      (.symm (.assoc a b (i.dual ⊙ₕ i))))
  have hw := (h.pair (g.perm (.comm _ _))).perm e
  exact (hw.perm (.prod (.refl _) (.comm _ _))).trace

end InCone

def NamedAdjoints (k : Subfield ℂ) (Γ : Menu) : Prop :=
  ∀ t ∈ Γ, InCone k Γ t.slots.dual (fun i => star (t.val i))

def StableCones (k : Subfield ℂ) (Γ : Menu) : Prop :=
  ∀ {A : Type} {a : Bundle A} {x : A → ℂ}, InCone k Γ a x →
    InCone k Γ a.dual (fun i => star (x i))

theorem NamedAdjoints.draw (hn : NamedAdjoints k Γ) (h : Draw k Γ a x) :
    InCone k Γ a.dual (fun i => star (x i)) := by
  induction h with
  | named ht => exact hn _ ht
  | scalar c hc =>
    have h := (actual (Draw.scalar (Γ := Γ) 1 k.one_mem)).scale (star c)
    convert h using 1 <;> try rfl
    funext j
    simp
  | @wire I _ _ _ n s hu =>
    have h := actual (Draw.wire (k := k) n (!s) hu)
    simpa [Bundle.dual,one_apply] using h
  | scale c hc _ ih =>
    convert ih.scale (star c) using 1
    funext j
    simp
  | pair _ _ ih ig =>
    convert ih.pair ig using 1 <;> try rfl
    funext j
    simp
  | perm p _ ih => exact ih.perm (dual_perm p)
  | trace _ ih =>
    simp only [Bundle.dual_pair] at ih
    simpa only [star_sum] using ih.trace
  | join _ _ ih ig =>
    simp only [Bundle.dual_pair] at ih ig
    convert ih.join ig using 1 <;> try rfl
    funext j
    simp [mul_comm]

theorem NamedAdjoints.stable (hn : NamedAdjoints k Γ) : StableCones k Γ :=
  fun {_} {a} {_} h => Cone.reversed (S := Draw k Γ a) (T := Draw k Γ a.dual) h (fun _ hy => hn.draw hy)

end Holant.Replica
