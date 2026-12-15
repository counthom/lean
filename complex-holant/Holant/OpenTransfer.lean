import Holant.OpenFull

/-!
# Transferring fullness without lifting a closing graph

A covariant producing the whole selected product from a new family
suffices if it preserves missing directions. The new family need not
have independent labels, a residual structure, or any fullness
assumption at its other cuts.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Network
open Classical Replica Residual
variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k k' : Subfield ℂ} {Γ : Menu} {x y : Data R N} {t : Choice N} {c : Closed R N}

namespace Frozen
open OpenProduct Strand

variable {i : X} {j : (N i).I} {z : Data R (oneNode t)}

theorem separate (m : HasUnit z () ⟨i,j⟩ ((N i).sector (t i) j))
    (L : Sq (letter R N i (t i) j))
    (h : Residual.axis ⟨i,j⟩ L *ᵥ row R (oneNode t) z () () = 0) : L = 0 := by
  apply m.returns.separate
  rintro ⟨⟨⟨⟩,_⟩,_⟩
  exact (kill_iff _ _ _).mpr h

variable {E' X' : Type} [Fintype E'] [Fintype X'] {S : E' → Edge} {J : X' → Node S}
    {v : Data S J} {a : X'} {b : (J a).I} {s : (edgeAt J a b).I}

theorem transfer (m : HasUnit (merge t x) () ⟨i,j⟩ ((N i).sector (t i) j))
    (P : Data S J → Data R (oneNode t))
    (poly : PolynomialMap cells cells P) (e : P v = merge t x)
    (cov : ∀ g, ∃ f, actOn (Vertex.wire (vertices R (oneNode t))) (P v) f =
      P (actOn (Vertex.wire (vertices S J)) v g))
    (preserve : ∀ (u : Data S J) (L : Sq ((edgeAt J a b).V s)),
      (∀ r, L * (words u a).rows b s r = 0) → L ≠ 0 →
      ∃ M : Sq (letter R N i (t i) j), M ≠ 0 ∧
        Residual.axis ⟨i,j⟩ M *ᵥ row R (oneNode t) (P u) () () = 0) :
    Returns v a b s := by
  obtain ⟨u,l,d⟩ := word_minimum v
  apply Returns.lift _ l
  apply returns_of_support d
  apply supported_of_separation
  have r : InOrbit (Vertex.wire (vertices R (oneNode t))) (P v) (P u) := by
    refine zClosure_map (F := P) poly l ?_
    rintro _ ⟨g,rfl⟩
    exact mem_zClosure (cov g)
  rw [e] at r
  intro L h
  by_contra n
  obtain ⟨M,p,q⟩ := preserve u L h n
  exact p (separate (m.follow r) M q)

end Frozen
end Holant.Layout.Network
