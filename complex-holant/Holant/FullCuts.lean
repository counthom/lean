import Holant.ReturningRows

/-!
# Collective support at every full residual cut

The fullness condition is a span of concrete returns in the original
list of words. The witness may involve a different wiring at each term.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Network
open Classical Replica Residual

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k k' : Subfield ℂ} {Γ : Menu} {x y : Data R N}

abbrev catalogue (x : Data R N) := named (Vertex.wire (vertices R N)) x
abbrev edgeAt (N : X → Node R) (i : X) (j : (N i).I) := (R ((N i).edge j)).sectors

abbrev wireAt (N : X → Node R) (i : X) (j : (N i).I) (s : (edgeAt N i j).I) :=
  (small R ((N i).edge j) s).side ((N i).sign j)

inductive ReturnAt (x : Data R N) (i : X) (j : (N i).I) :
    (s : (edgeAt N i j).I) → Sq ((edgeAt N i j).V s) → Prop
  | cut (t : (N i).label.ι)
      (M : Matrix (tailPack (word R N i t) j).ι (letter R N i t j) ℂ)
      (h : HasMap ⊤ (catalogue x) (tailPack (word R N i t) j).slots.dual (word R N i t j) M) :
      ReturnAt x i j ((N i).sector t j) ((piece R N i t).row j (x ⟨i,t⟩) * M)

def Returns (x : Data R N) (i : X) (j : (N i).I) (s : (edgeAt N i j).I) :=
  (1 : Sq ((edgeAt N i j).V s)) ∈ Submodule.span ℂ {M | ReturnAt x i j s M}

def FullCuts (x : Data R N) := ∀ i j s, Returns x i j s

variable {v : Values (catalogue x)}

theorem ReturnAt.follow (h : Follows (Vertex.wire (vertices R N)) x y v)
    {i : X} {j : (N i).I} {s : (edgeAt N i j).I} {M}
    (m : ReturnAt x i j s M) :
    ∃ B, ReturnAt y i j s B ∧ Carries (catalogue x) v (wireAt N i j s) M B := by
  cases m with
  | cut t M u =>
    obtain ⟨F,hF,e,f⟩ := h.2.2 ⟨i,t⟩
    obtain ⟨L,l,r⟩ := (piece R N i t).returning j hF u v
    rw [e,f] at r
    exact ⟨_,.cut t L (Draw.mono h.2.1 l),r⟩

theorem Returns.transport {i : X} {j : (N i).I} {a : (edgeAt N i j).I}
    (s : Returns x i j a) (r : InOrbit (Vertex.wire (vertices R N)) x y) :
    Returns y i j a := by
  obtain ⟨v,h⟩ := r.replay
  let S := {M | ReturnAt y i j a M}
  have e : ∀ M ∈ Submodule.span ℂ {M | ReturnAt x i j a M},
      ∃ L ∈ Submodule.span ℂ S, Carries (catalogue x) v (wireAt N i j a) M L := by
    intro M hM
    induction hM using Submodule.span_induction with
    | mem _ m =>
      obtain ⟨L,l,u⟩ := ReturnAt.follow h m
      exact ⟨L,Submodule.subset_span l,u⟩
    | zero => exact ⟨0,Submodule.zero_mem _,Carries.zero⟩
    | add _ _ _ _ ih ih' =>
      obtain ⟨L,l,u⟩ := ih
      obtain ⟨B,b,r⟩ := ih'
      exact ⟨_,Submodule.add_mem _ l b,u.add r⟩
    | smul z _ _ ih =>
      obtain ⟨L,l,u⟩ := ih
      exact ⟨_,Submodule.smul_mem _ z l,u.smul z⟩
  obtain ⟨L,l,u⟩ := e 1 s
  rwa [u.unique Carries.one h.1] at l

theorem FullCuts.transport (s : FullCuts x) (r : InOrbit (Vertex.wire (vertices R N)) x y) :
    FullCuts y := fun i j a => (s i j a).transport r

end Holant.Layout.Network
