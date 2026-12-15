import Holant.TiedMixed

/-! # Cutting one retained strand without disturbing the grouped strands -/

open Matrix
noncomputable section
namespace Holant.Layout.Tied.Grouped
open Classical Replica Residual Network Tower Compression Compression.Sheets
variable {K M U X : Type} [Fintype K] [DecidableEq K] [Fintype M] [Fintype U]
    [Fintype X] {R : M ⊕ U → Edge} {N : X → Node R} {x : Data R N}
variable {r : Scheme K}
variable {i : X} {j : (N i).I} {s : (edgeAt N i j).I} {t : CopiesAt K ((N i).edge j)}

structure Focus (K : Type) [Fintype K] [DecidableEq K] (R : M ⊕ U → Edge)
    (e : M ⊕ U) (t : CopiesAt K e) (s : (R e).sectors.I) where
  layer : K
  read : (R e).sectors.V s ≃ space R e s t
  atLayer : ∀ f, split K R e s f t = read (f layer)
  replaceAt : ∀ f b, split K R e s (Function.update f layer b) =
    Function.update (split K R e s f) t (read b)

def retained : M ⊕ U → Prop
  | .inl _ => False
  | .inr _ => True

def focus (R : M ⊕ U → Edge) (e : M ⊕ U) (t : CopiesAt K e)
    (s : (R e).sectors.I) (h : retained e) : Focus K R e t s := by
  cases e
  · exact h.elim
  exact ⟨t,Equiv.refl _,fun _ => rfl,fun _ _ => rfl⟩

omit [Fintype X] in
theorem single (h : Tags R r) (u : (N i).label.ι)
    (d : Focus K R ((N i).edge j) t ((N i).sector u j)) :
    (shape h i u).single d.layer j ⟨j,t⟩ d.read := by
  intro z
  refine ⟨d.atLayer (fun k => z (k,j)),fun b => ?_⟩
  let w := Function.update z (d.layer,j) b
  have e : (fun k => w (k,j)) = Function.update (fun k => z (k,j)) d.layer b := by
    funext k
    by_cases v : k = d.layer
    · subst k; simp only [w,Function.update_self]
    rw [Function.update_of_ne v]
    exact Function.update_of_ne (show (k,j) ≠ (d.layer,j) from fun e => v (congrArg Prod.fst e)) _ _
  funext a
  obtain ⟨l,c⟩ := a
  by_cases g : l = j
  · subst l
    change split K R _ ((N i).sector u j) (fun k => w (k,j)) c = _
    rw [e,d.replaceAt]
    by_cases v : c = t
    · subst c; erw [Function.update_self,Function.update_self]; rfl
    erw [Function.update_of_ne v,Function.update_of_ne
      (show (⟨j,c⟩ : (nodes K N i).I) ≠ ⟨j,t⟩ by simpa using v)]
    rfl
  have p : (fun k => w (k,l)) = fun k => z (k,l) :=
    funext fun k => Function.update_of_ne
      (show (k,l) ≠ (d.layer,j) from fun e => g (congrArg Prod.snd e)) _ _
  change split K R _ ((N i).sector u l) (fun k => w (k,l)) c = _
  erw [p,Function.update_of_ne
    (show (⟨l,c⟩ : (nodes K N i).I) ≠ ⟨j,t⟩ from fun q => g (congrArg Sigma.fst q))]
  rfl

end Holant.Layout.Tied.Grouped
