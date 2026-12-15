import Holant.FaceCopies

/-! # A single missing direction is visible on each sheet -/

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

def onSheet (j : K) (p : U × Bool) := ((j,p.1),p.2)

omit [Fintype K] [Fintype U] in
theorem flatten_update (x : Bounds (spread K r)) (j : K) (p : U × Bool) (a : Space r p) :
    flatten K r (Function.update x (onSheet j p) a) =
      Function.update (flatten K r x) j (Function.update (flatten K r x j) p a) := by
  funext k q
  change Function.update x (onSheet j p) a (onSheet k q) = _
  by_cases e : k = j
  · subst k
    rw [Function.update_self]
    by_cases v : q = p
    · subst q; erw [Function.update_self,Function.update_self]
    erw [Function.update_of_ne (show onSheet j q ≠ onSheet j p by simp [onSheet,
      show ¬ (q.1 = p.1 ∧ q.2 = p.2) from fun e => v (Prod.ext e.1 e.2)]),Function.update_of_ne v]
    rfl
  erw [Function.update_of_ne e,Function.update_of_ne
    (show onSheet k q ≠ onSheet j p from fun w => e (congrArg (fun z => z.1.1) w))]
  rfl

theorem repeated_zero (r : Profile S) (v : K → Bounds r → ℂ) (j : K) (p : U × Bool)
    (L : Sq (Space r p)) (m : Residual.axis p L *ᵥ v j = 0) :
    Residual.axis (onSheet j p) L *ᵥ repeated r v = 0 := by
  have g : Residual.axis (onSheet j p) L *ᵥ repeated r v =
      (Residual.axis j (Residual.axis p L) *ᵥ OpenProduct.tensor v) ∘ flatten K r := by
    funext x
    erw [axis_action,Function.comp_apply,axis_action]
    change _ = (Residual.axis p L *ᵥ (fun z => OpenProduct.tensor v
      (Function.update (flatten K r x) j z))) (flatten K r x j)
    erw [axis_action]
    refine Finset.sum_congr rfl fun a _ => ?_
    erw [repeated,Function.comp_apply,flatten_update]
    rfl
  erw [g,kill_tensor v _ m]
  rfl

end Holant.Layout.Network.Faces
