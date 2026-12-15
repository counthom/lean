import Holant.Interpolation
import Holant.ResidualZariski

/-!
# Polynomial operations on diagram closures

The residual calculations and the complex derivation rules use equivalent
definitions of closure. This file connects them and supplies coordinate
operations used in the diagram calculus.
-/

open MvPolynomial
noncomputable section
namespace Holant
open Classical

variable {U V W : Type*} {A B I : Type} {c : U → A → ℂ} {d : V → B → ℂ}
  {S : Set U} {T : Set V} {x : U} {f g : U → ℂ}

theorem zClosure_iff : x ∈ zClosure c S ↔ x ∈ Residual.zClosure c S :=
  Residual.mem_zClosure_iff.symm

def PolyFn (c : U → A → ℂ) (f : U → ℂ) := ∃ p : MvPolynomial A ℂ, ∀ x, eval (c x) p = f x

theorem PolyFn.var (c : U → A → ℂ) (i : A) : PolyFn c (fun x => c x i) :=
  ⟨X i,fun _ => eval_X _⟩

theorem PolyFn.const (c : U → A → ℂ) (z : ℂ) : PolyFn c (fun _ => z) :=
  ⟨C z,fun _ => eval_C _⟩

theorem PolyFn.add (hf : PolyFn c f) (hg : PolyFn c g) : PolyFn c (fun x => f x + g x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p+q,fun x => by rw [map_add,hp,hq]⟩

theorem PolyFn.mul (hf : PolyFn c f) (hg : PolyFn c g) : PolyFn c (fun x => f x * g x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p*q,fun x => by rw [map_mul,hp,hq]⟩

theorem PolyFn.sum {v : U → I → ℂ} [Fintype I] (h : ∀ i, PolyFn c (fun x => v x i)) :
    PolyFn c (fun x => ∑ i, v x i) := by
  choose p hp using h
  exact ⟨∑ i, p i,fun x => by simp [hp]⟩

theorem PolyFn.prod {v : U → I → ℂ} [Fintype I] (h : ∀ i, PolyFn c (fun x => v x i)) :
    PolyFn c (fun x => ∏ i, v x i) := by
  choose p hp using h
  exact ⟨∏ i, p i,fun x => by simp [hp]⟩

theorem PolyFn.linear [Fintype I] {v : U → I → ℂ} (h : ∀ i, PolyFn c (fun x => v x i))
    (L : (I → ℂ) →ₗ[ℂ] ℂ) : PolyFn c (fun x => L (v x)) := by
  have he (x : U) : v x = ∑ i, v x i • (Pi.single i (1 : ℂ) : I → ℂ) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  have h' := PolyFn.sum (c := c) (v := fun x i => v x i * L (Pi.single i 1))
    (fun i => (h i).mul (.const _ _))
  convert h' using 1
  funext x
  conv_lhs => rw [he x,map_sum]
  simp

theorem PolyFn.zero (h : PolyFn c f) (hx : x ∈ zClosure c S)
    (hs : ∀ y ∈ S, f y = 0) : f x = 0 := by
  obtain ⟨p,hp⟩ := h
  rw [← hp x]
  exact hx _ fun y hy => (hp y).trans (hs y hy)

theorem PolyFn.equal (hf : PolyFn c f) (hg : PolyFn c g) (hx : x ∈ zClosure c S)
    (hs : ∀ y ∈ S, f y = g y) : f x = g x := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  have he := hx (p-q) (fun y hy => by rw [map_sub,hp,hq,hs y hy,sub_self])
  rwa [map_sub,hp,hq,sub_eq_zero] at he

theorem zClosure_map {F : U → V} (h : ∀ i, PolyFn c (fun x => d (F x) i))
    (hx : x ∈ zClosure c S) (hs : ∀ y ∈ S, F y ∈ zClosure d T) :
    F x ∈ zClosure d T :=
  zClosure_iff.mpr (Residual.PolynomialMap.map_zClosure (f := F) h
    (zClosure_iff.mp hx) (fun _ hy => zClosure_iff.mp (hs _ hy)))

end Holant
