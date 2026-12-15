import Holant.Scalars
import Mathlib.Order.Filter.Germ.Basic

/-!
# Approximation by real points of a subfield

A germ represents a sequence up to eventual equality. For a finite
tuple we will construct germs preserving every field identity of that
tuple over the real part of the coefficient field. Convergence of the
representatives makes each nonzero denominator eventually invertible.
-/

open Filter Topology Polynomial
noncomputable section
namespace Holant.RealDescent
open Classical

abbrev G := Germ (atTop : Filter ℕ) ℝ
abbrev seq (f : ℕ → ℝ) : G := Germ.ofFun f
abbrev fixed (x : ℝ) := seq fun _ => x

def Good (K : Subfield ℝ) (x : ℝ) (g : G) : Prop :=
  ∃ f : ℕ → ℝ, seq f = g ∧ Tendsto f atTop (𝓝 x) ∧ ∀ᶠ i in atTop, f i ∈ K

variable {K E : Subfield ℝ} {x y : ℝ} {g h : G}

theorem Good.fixed (hx : x ∈ K) : Good K x (fixed x) :=
  ⟨_,rfl,tendsto_const_nhds,Eventually.of_forall fun _ => hx⟩

theorem Good.add (hg : Good K x g) (hh : Good K y h) : Good K (x+y) (g+h) := by
  obtain ⟨u,rfl,hu,hu'⟩ := hg
  obtain ⟨v,rfl,hv,hv'⟩ := hh
  exact ⟨fun i => u i + v i,rfl,hu.add hv,(hu'.and hv').mono fun _ he => K.add_mem he.1 he.2⟩

theorem Good.mul (hg : Good K x g) (hh : Good K y h) : Good K (x*y) (g*h) := by
  obtain ⟨u,rfl,hu,hu'⟩ := hg
  obtain ⟨v,rfl,hv,hv'⟩ := hh
  exact ⟨fun i => u i * v i,rfl,hu.mul hv,(hu'.and hv').mono fun _ he => K.mul_mem he.1 he.2⟩

theorem Good.inv (hg : Good K x g) (hx : x ≠ 0) : Good K x⁻¹ g⁻¹ := by
  obtain ⟨u,rfl,hu,hu'⟩ := hg
  exact ⟨fun i => (u i)⁻¹,rfl,hu.inv₀ hx,hu'.mono fun _ he => K.inv_mem he⟩

theorem Good.cancel (hg : Good K x g) (hx : x ≠ 0) : g * g⁻¹ = 1 := by
  obtain ⟨u,rfl,hu,_⟩ := hg
  change seq (fun i => u i * (u i)⁻¹) = seq (fun _ => 1)
  exact Germ.coe_eq.mpr ((hu.eventually_ne hx).mono fun _ he => mul_inv_cancel₀ he)

theorem Good.pow (hg : Good K x g) (n : ℕ) : Good K (x^n) (g^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact Good.fixed K.one_mem
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul hg

theorem Good.sum {I : Type} {v : I → ℝ} {w : I → G} {s : Finset I}
    (hs : ∀ i ∈ s, Good K (v i) (w i)) : Good K (∑ i ∈ s, v i) (∑ i ∈ s, w i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Good.fixed K.zero_mem
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (hs a (by simp)).add (ih fun i hi => hs i (by simp [hi]))

structure Approx (K E : Subfield ℝ) where
  le : K ≤ E
  f : E →+* G
  good : ∀ x : E, Good K x (f x)
  fix : ∀ x : E, (x : ℝ) ∈ K → f x = fixed x

def start (K : Subfield ℝ) : Approx K K where
  le := le_rfl
  f := {toFun := fun x => fixed x
        map_zero' := rfl
        map_one' := rfl
        map_mul' _ _ := rfl
        map_add' _ _ := rfl}
  good x := Good.fixed x.property
  fix _ _ := rfl

theorem Approx.eval (a : Approx K E) (hg : Good K x g) (p : E[X]) :
    Good K (aeval x p) (p.eval₂ a.f g) := by
  rw [aeval_def,eval₂_eq_sum_range,eval₂_eq_sum_range]
  exact Good.sum fun i _ => (a.good (p.coeff i)).mul (hg.pow _)

structure Lift (a : Approx K E) (x : ℝ) (g : G) : Prop where
  good : Good K x g
  root : (minpoly E x).eval₂ a.f g = 0

variable {a : Approx K E}

theorem Lift.zero (l : Lift a x g) {p : E[X]} (hp : aeval x p = 0) :
    p.eval₂ a.f g = 0 := by
  obtain ⟨q,rfl⟩ := minpoly.dvd E x hp
  rw [eval₂_mul,l.root,zero_mul]

theorem Lift.eq (l : Lift a x g) {p q : E[X]} (hp : aeval x p = aeval x q) :
    p.eval₂ a.f g = q.eval₂ a.f g := by
  have he := l.zero (p := p-q) (by rw [map_sub,hp,sub_self])
  rwa [eval₂_sub,sub_eq_zero] at he

end Holant.RealDescent
