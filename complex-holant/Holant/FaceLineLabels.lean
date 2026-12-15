import Holant.FaceSurvival

/-!
# Line labels on the opposite network

The negative and positive incidences use their own labels. A choice
of labels refers to one table at each local vertex, including when
several measured edges have both ends at the same vertex.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Strand Frozen
variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {x y : Data R N} {t : Choice N} {c : Closed R N}
variable {M U : Type} [Fintype M] [Fintype U] [DecidableEq M] [DecidableEq U] {A : M → Edge} {S : U → Edge}
    {l : Profile A} {r : Profile S}
variable {F : X → Node (edges A S)} {γ : Closed (edges A S) F}
    {u : Data (edges A S) F} {τ : Choice F}
variable {K : Type} [Fintype K] [DecidableEq K]
variable {V : M → Type} [∀ i, Fintype (V i)]

abbrev Labels (V : M → Type) := ∀ i, V i

def endsAt (name : ∀ i, V i → (A i).sectors.I) (x y : Labels V) : Profile A :=
  fun p => name p.1 (if p.2 then y p.1 else x p.1)

structure Lines (F : X → Node (edges A S)) (r : Profile S) (V : M → Type) where
  thin : Thin A
  closed : Closed (edges A S) F
  name : ∀ i, V i → (A i).sectors.I
  choose : Labels V → Labels V → Choice F
  fit : ∀ x y, Fits (choose x y) (mixed (endsAt name x y) r)

namespace Lines
variable (d : Lines F r V)

def readout (u : Data (edges A S) F) (x y : Labels V) := expose d.thin d.closed (d.fit x y) u
def shuffle (π : M → Equiv.Perm K) (x : K → Labels V) (j : K) : Labels V :=
  fun i => x (π i j) i

omit [DecidableEq U] [DecidableEq M] [DecidableEq K] [Fintype X] [∀ i, Fintype (V i)] in
theorem cancel (π : M → Equiv.Perm K) (x : K → Labels V) (g : Change) :
    (∏ j, charge S g (endsAt d.name (x j) (shuffle π x j))) = 1 := by
  simp only [charge,endsAt,Fintype.prod_bool,ite_true,Bool.false_eq_true,ite_false,shuffle]
  rw [Finset.prod_comm]
  apply Finset.prod_eq_one
  intro i _
  rw [Finset.prod_mul_distrib,Equiv.prod_comp (π i)
    (fun j => scalar (A := A) S g i (d.name i (x j i)) true),← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun j _ =>
    (Fintype.prod_bool _).symm.trans (scalar_cancel d.thin S g i (d.name i (x j i)))

def expansion (π : M → Equiv.Perm K) (c : (K → Labels V) → ℂ) :
    Expansion F r K (K → Labels V) where
  thin := d.thin
  closed := d.closed
  labels x j := endsAt d.name (x j) (shuffle π x j)
  chosen x j := d.choose (x j) (shuffle π x j)
  fit _ _ := d.fit _ _
  cancel := d.cancel π
  coef := c

end Lines
end Holant.Layout.Network.Faces
