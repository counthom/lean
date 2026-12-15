import Holant.FaceFull

/-! # Removing the singleton coordinates of line ends -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Strand Frozen
variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {x y : Data R N} {t : Choice N} {c : Closed R N}
variable {M U : Type} [Fintype M] [Fintype U] {A : M → Edge} {S : U → Edge}
    {l : Profile A} {r : Profile S}

abbrev edges (A : M → Edge) (S : U → Edge) : M ⊕ U → Edge := Sum.elim A S

def mixed (l : Profile A) (r : Profile S) : Profile (edges A S)
  | (.inl m,b) => l (m,b)
  | (.inr u,b) => r (u,b)

def Thin (A : M → Edge) := ∀ m a, Subsingleton ((A m).sectors.V a)

def fill (l : Profile A) (r : Profile S) (x : Bounds r) : Bounds (mixed l r)
  | (.inl _,_) => Classical.arbitrary _
  | (.inr u,b) => x (u,b)

def trim (a : Thin A) (l : Profile A) (r : Profile S) : Bounds r ≃ Bounds (mixed l r) where
  toFun := fill l r
  invFun x i := x (.inr i.1,i.2)
  left_inv _ := rfl
  right_inv x := by
    funext p
    obtain ⟨i,b⟩ := p
    cases i with
    | inl m => exact (a m (l (m,b))).elim _ _
    | inr u => rfl

def keep (p : U × Bool) : (M ⊕ U) × Bool := (.inr p.1,p.2)

variable [DecidableEq M] [DecidableEq U]

theorem trim_axis (a : Thin A) (l : Profile A) (r : Profile S) (p : U × Bool)
    (L : Sq (Space r p)) (v : Bounds (mixed l r) → ℂ) :
    Residual.axis p L *ᵥ (v ∘ trim a l r) =
      (Residual.axis (keep p) L *ᵥ v) ∘ trim a l r := by
  apply axis_congr (i := p) (j := keep p) (trim a l r) (Equiv.refl _) (fun _ => rfl)
  intro x z
  funext q
  obtain ⟨i,b⟩ := q
  cases i with
  | inl m => exact (a m (l (m,b))).elim _ _
  | inr u =>
    by_cases h : (u,b) = p
    · subst p
      change Function.update x (u,b) z (u,b) =
        Function.update (trim a l r x) (keep (M := M) (u,b)) z (keep (u,b))
      erw [Function.update_self,Function.update_self]
    have w : (Sum.inr u,b) ≠ keep (M := M) p := fun e => h
      (Prod.ext (Sum.inr.inj (congrArg Prod.fst e)) (congrArg (fun z : (M ⊕ U) × Bool => z.2) e))
    rw [Function.update_of_ne w]
    exact Function.update_of_ne h _ _

end Holant.Layout.Network.Faces
