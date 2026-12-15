import Holant.GraphBalance
import Holant.VisibleWords
import Holant.GraphEvaluation

/-! # Return hypotheses only on edges with a sector larger than one -/

open Matrix
noncomputable section
namespace Holant.Layout.Network
open Classical Replica Residual

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k k' : Subfield ℂ} {Γ : Menu} {x y : Data R N}

def OrdinaryCuts (x : Data R N) := ∀ i j,
  (∀ s, Returns x i j s) ∨ ∀ s, Fintype.card ((edgeAt N i j).V s) = 1

def Regular (y : Data R N) := ∀ i, (words y i).Regular

theorem Supported.regular (u : Supported y) : Regular y :=
  fun i j => Or.inl (u i j)

theorem FullCuts.ordinary (h : FullCuts x) : OrdinaryCuts x :=
  fun i j => Or.inl (h i j)

theorem Minimum.regular (h : Minimum k k' Γ R N x y) (f : OrdinaryCuts x)
    (u : ∀ i, Nonempty (Active y i)) : Regular y := by
  intro i j
  rcases f i j with e|e
  · exact Or.inl fun s => ((e s).transport h.orbit).supported
  exact Or.inr ⟨e,u i⟩

theorem Closed.seen (c : Closed R N) (i : X) (j : (N i).I) (s : (edgeAt N i j).I) :
    Seen y ⟨(N i).edge j,s⟩ ((N i).sign j) ↔ Nonempty ((words y i).At j s) := by
  constructor
  · rintro ⟨l,t,m,e,g⟩
    have r : (⟨l,m⟩ : Incidence R N) = ⟨i,j⟩ := c.injective (Prod.ext (congrArg Sigma.fst e) g)
    cases r
    exact ⟨t,eq_of_heq (Sigma.mk.inj e).2⟩
  rintro ⟨t,rfl⟩
  exact ⟨i,t,j,rfl,rfl⟩

theorem Regular.sector (f : Regular y) (c : Closed R N) (e : E) (b : Bool) :
    (∀ s, Seen y ⟨e,s⟩ b) ∨
      (∀ s, Fintype.card ((R e).sectors.V s) = 1) ∧ ∃ s, Seen y ⟨e,s⟩ b := by
  obtain ⟨⟨i,j⟩,h⟩ := c.surjective (e,b)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  rcases f i j with h|⟨h,⟨t⟩⟩
  · exact Or.inl (fun s => (c.seen i j s).mpr (h.hit s))
  exact Or.inr ⟨h,_,i,t,j,rfl,rfl⟩

theorem Regular.hit (f : Regular y) (i : X) (j : (N i).I) (s : (edgeAt N i j).I)
    (e : Fintype.card ((edgeAt N i j).V s) ≠ 1) : Nonempty ((words y i).At j s) := by
  rcases f i j with a|a
  · exact a.hit s
  exact (e (a.1 s)).elim

end Holant.Layout.Network
