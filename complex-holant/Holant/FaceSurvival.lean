import Holant.FaceExpansion

/-! # Fullness on the original sector from a product expansion -/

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
variable {Q : Type} [Fintype Q]

namespace Expansion
variable (e : Expansion F r K Q)

theorem orbit {v : Data (edges A S) F}
    (h : InOrbit (Vertex.wire (vertices (edges A S) F)) u v) :
    Orbit (spread K r) (e.build u) (e.build v) := by
  refine zClosure_map (F := e.build) (c := cells) (d := id) e.polynomial h ?_
  rintro _ ⟨g,rfl⟩
  exact mem_zClosure (e.act_build u g)

theorem detect (p : U × Bool) (L : Sq (Space r p)) (m : Defect u (keep p) (r p) L) (j : K) :
    Residual.axis (onSheet j p) L *ᵥ e.build u = 0 := by
  rw [build,mulVec_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [mulVec_smul]
  exact (congrArg (e.coef i • ·) (repeated_zero r (e.face u i) j p L
    (m.exposed e.thin (e.fit i j) p L))).trans (smul_zero _)

theorem full [Nonempty K] (h : Robust (spread K r) (e.build u)) (p : U × Bool) :
    FullAt u (keep p) (r p) := by
  apply full_of_detection
  intro v g L m
  let j := Classical.arbitrary K
  exact h _ (e.orbit g) (onSheet j p) L (e.detect p L m j)

end Expansion
end Holant.Layout.Network.Faces
