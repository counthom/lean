import Holant.FaceThin

/-! # Witnesses for a deficient edge, independent of vertex indexing -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Strand Frozen
variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {x y : Data R N} {t : Choice N} {c : Closed R N}
variable [DecidableEq E]

inductive Defect (x : Data R N) :
    ∀ a : E × Bool, ∀ s, Sq ((R a.1).sectors.V s) → Prop
  | slot (p : Incidence R N) {s : (edgeAt N p.1 p.2).I} (L : Sq ((edgeAt N p.1 p.2).V s))
      (m : Missing x p s L) : Defect x (address R N p) s L

theorem Defect.zero {d : Profile R} (c : Closed R N) (h : Fits t d) {a : E × Bool}
    {L : Sq (Space d a)} (q : Defect x a (d a) L) :
    Residual.axis a L *ᵥ sample c h x = 0 := by
  have g : ∀ {a : E × Bool} {s : (R a.1).sectors.I} {L : Sq ((R a.1).sectors.V s)},
      Defect x a s L → ∀ e : s = d a, Residual.axis a
      (L.submatrix (recast (R := R) (e := a.1) e).symm
        (recast (R := R) (e := a.1) e).symm) *ᵥ sample c h x = 0 := by
    rintro a s L m
    cases m with
    | @slot p s M v =>
      intro e
      subst s
      exact Missing.sample_zero h p M v
  exact g q rfl

abbrev Addressed (R : E → Edge) := Σ a : E × Bool, (R a.1).sectors.I

def FullAt (x : Data R N) (a : E × Bool) (s : (R a.1).sectors.I) :=
  ∀ (p : Incidence R N) (r : (edgeAt N p.1 p.2).I),
    (⟨a,s⟩ : Addressed R) = ⟨address R N p,r⟩ → Returns x p.1 p.2 r

omit [DecidableEq E] in
theorem full_of_detection (a : E × Bool) (s : (R a.1).sectors.I)
    (n : ∀ u, InOrbit (Vertex.wire (vertices R N)) x u →
      ∀ L, Defect u a s L → L = 0) : FullAt x a s := by
  rintro p r e
  obtain ⟨rfl⟩ := e
  obtain ⟨u,l,m⟩ := word_minimum x
  apply Returns.lift _ l
  apply returns_of_support m
  exact supported_of_separation _ fun L v => n _ l _ (.slot p L v)

end Holant.Layout.Network.Faces
