import Holant.Replay
import Holant.ActualClosure

/-!
# Several cone points over the same moving menu

A sample is a limit of values of polynomial constructions on an entire
parameter space. Different constructions can be chosen independently,
but they are then evaluated at the same parameter.
-/

noncomputable section
namespace Holant.Replica
open Classical

variable {U V W : Type*} {I J K : Type} {u : U → I → ℂ} {c : V → J → ℂ} {d : W → K → ℂ}
  {T : U → V → Prop} {R : U → W → Prop} {x : U} {v : V} {w : W}

def samples (u : U → I → ℂ) (c : V → J → ℂ) (T : U → V → Prop) (x : U) : Set V :=
  {v | ∃ F : U → V, Residual.PolynomialMap u c F ∧ F x = v ∧ ∀ z, T z (F z)}

def Sample (u : U → I → ℂ) (c : V → J → ℂ) (T : U → V → Prop) (x : U) (v : V) : Prop :=
  v ∈ zClosure c (samples u c T x)

def sideBySide (c : V → J → ℂ) (d : W → K → ℂ) (v : V × W) : J ⊕ K → ℂ :=
  Sum.elim (c v.1) (d v.2)

variable {S : Set U} {Q : Set W}

theorem Sample.pair (a : Sample u c T x v) (b : Sample u d R x w) :
    Sample u (sideBySide c d) (fun z t => T z t.1 ∧ R z t.2) x (v,w) := by
  refine zClosure_map (F := fun y => (y,w)) ?_ a ?_
  · rintro (i|i)
    · exact PolyFn.var c i
    exact PolyFn.const c (d w i)
  rintro _ ⟨F,hF,rfl,hT⟩
  refine zClosure_map (F := fun y => (F x,y)) ?_ b ?_
  · rintro (i|i)
    · exact PolyFn.const d (c (F x) i)
    exact PolyFn.var d i
  rintro _ ⟨G,hG,rfl,hR⟩
  refine mem_zClosure ⟨fun z => (F z,G z),?_,rfl,fun z => ⟨hT z,hR z⟩⟩
  rintro (i|i)
  · exact hF i
  exact hG i

theorem poly_compose {F : U → V} {G : V → W} (h : Residual.PolynomialMap u c F)
    (g : Residual.PolynomialMap c d G) : Residual.PolynomialMap u d (fun y => G (F y)) := by
  intro i
  obtain ⟨p,hp⟩ := g i
  obtain ⟨q,hq⟩ := h.pull p
  exact ⟨q,fun y => (hq y).trans (hp (F y))⟩

theorem Sample.visit (a : Sample u c T x v) (h : x ∈ zClosure u S)
    (G : V → W) (g : Residual.PolynomialMap c d G)
    (r : ∀ z ∈ S, ∀ y, T z y → G y ∈ zClosure d Q) : G v ∈ zClosure d Q := by
  refine zClosure_map (F := G) g a ?_
  rintro _ ⟨F,hF,rfl,hT⟩
  exact zClosure_map (F := fun y => G (F y)) (poly_compose hF g) h
    (fun z hz => r z hz _ (hT z))

variable {Γ : Menu} {k : Subfield ℂ} {A : Type} {a : Bundle A} {t : Values Γ}
    {y : A → ℂ}

theorem InCone.sample (h : InCone k (changed Γ t) a y) :
    Sample (coords Γ) id (fun z => InCone k (changed Γ z) a) t y := by
  refine zClosure_mono ?_ h.drawings
  rintro _ (rfl|hy)
  · exact ⟨fun _ => 0,fun _ => PolyFn.const _ _,rfl,fun _ => InCone.zero _ _ _⟩
  obtain ⟨F,hF,rfl⟩ := replay (k := k) (v := t) (Γ := Γ) hy
  exact ⟨F,hF.poly,rfl,fun z => .actual (hF.draw z)⟩

end Holant.Replica
