import Holant.TraceQuotient

/-!
# Nonzero-trace returns suffice over the complex numbers

Any multiplicatively closed complex subspace containing all nonzero-trace
members of a multiplicative matrix set also contains the identity, provided
the span of the set does. There is no finiteness assumption on the set.
-/

open Matrix
open scoped Pointwise
noncomputable section
namespace Holant.Visibility
open Classical Module
variable {A : Type} [Fintype A] [DecidableEq A] {C : Context A} {e s t m n : Sq A}

theorem Context.all (C : Context A) (d : ℕ) :
    ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
      ∀ ρ : Action C V, finrank ℂ V = d → ρ.attained := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro V _ _ _ ρ u
    cases subsingleton_or_nontrivial V with
    | inl z => exact ⟨_,C.B.zero_mem,fun _ => Subsingleton.elim _ _⟩
    | inr z =>
      by_cases f : ρ.irreducible
      · exact f.attained
      unfold Action.irreducible at f
      push Not at f
      obtain ⟨U,inv,nb,nt⟩ := f
      obtain ⟨T,p⟩ := U.exists_isCompl
      have l : ρ.stable U := fun _ a x b => Action.on_span (fun _ m => inv _ m x b) a
      have v : T ≠ ⊤ := by
        intro r
        exact nb (by simpa only [r,inf_top_eq] using p.disjoint.eq_bot)
      exact Action.combine p.symm l
        (ih _ ((Submodule.finrank_lt nt).trans_eq u) _ rfl)
        (ih _ ((Submodule.finrank_lt v).trans_eq u) _ rfl)

def natural (C : Context A) : Action C (A → ℂ) where
  act := Matrix.toLinAlgEquiv'.toLinearMap
  one := fun x => by
    change Matrix.toLin' (1 : Sq A) x = x
    rw [Matrix.toLin'_one]; rfl
  mul := fun {s t} _ _ x => by
    change Matrix.toLin' (s*t) x = Matrix.toLin' s (Matrix.toLin' t x)
    rw [Matrix.toLin'_mul]; rfl

theorem Context.identity (C : Context A) : (1 : Sq A) ∈ C.B := by
  obtain ⟨b,h,g⟩ := C.all _ (natural C) rfl
  have e : b = 1 := by
    apply Matrix.toLinAlgEquiv'.injective
    exact LinearMap.ext (fun x => (g x).trans ((natural C).one x).symm)
  exact e ▸ h

theorem visible {S : Set (Sq A)} {B : Submodule ℂ (Sq A)}
    (h : ∀ s ∈ S, ∀ t ∈ S, s*t ∈ S) (o : 1 ∈ Submodule.span ℂ S)
    (b : ∀ s ∈ B, ∀ t ∈ B, s*t ∈ B) (v : ∀ s ∈ S, s.trace ≠ 0 → s ∈ B) :
    (1 : Sq A) ∈ B :=
  (prepare h o b v).identity.1

theorem tied {S : Set (Sq A)} {B : Submodule ℂ (Sq A)} (k : ℕ)
    (h : ∀ s ∈ S, ∀ t ∈ S, s*t ∈ S) (o : 1 ∈ Submodule.span ℂ S)
    (b : ∀ s ∈ B, ∀ t ∈ B, s*t ∈ B)
    (v : ∀ s ∈ S, (s.trace ^ k) • s ∈ B) : (1 : Sq A) ∈ B := by
  refine visible h o b ?_
  intro s a n
  have m := B.smul_mem (s.trace ^ k)⁻¹ (v s a)
  rwa [inv_smul_smul₀ (pow_ne_zero _ n)] at m

end Holant.Visibility
