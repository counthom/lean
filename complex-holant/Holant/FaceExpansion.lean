import Holant.FaceReplicaKill

/-!
# Polynomial combinations of products with cancelling line scalars

Each term chooses a local label assignment on each sheet. Changing
the input tensor acts by the same basis change on every output copy.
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
variable {Q : Type} [Fintype Q]

structure Expansion (F : X → Node (edges A S)) (r : Profile S) (K Q : Type) [Fintype K] where
  thin : Thin A
  closed : Closed (edges A S) F
  labels : Q → K → Profile A
  chosen : Q → K → Choice F
  fit : ∀ i j, Fits (chosen i j) (mixed (labels i j) r)
  cancel : ∀ i (g : Change), (∏ j, charge S g (labels i j)) = 1
  coef : Q → ℂ

namespace Expansion
variable (e : Expansion F r K Q)

def face (u : Data (edges A S) F) (i : Q) (j : K) :=
  expose e.thin e.closed (e.fit i j) u

def build (u : Data (edges A S) F) : Bounds (spread K r) → ℂ :=
  ∑ i, e.coef i • repeated r (e.face u i)

omit [DecidableEq U] [DecidableEq M] [DecidableEq K] in
theorem entry (u : Data (edges A S) F) (w : Bounds (spread K r)) :
    e.build u w = ∑ i, e.coef i * ∏ j, e.face u i j (flatten K r w j) := by
  rw [build,Finset.sum_apply]
  rfl

omit [DecidableEq U] [DecidableEq M] [DecidableEq K] in
theorem polynomial (w : Bounds (spread K r)) :
    PolyFn cells (fun v : Data (edges A S) F => e.build v w) := by
  simp only [entry]
  exact PolyFn.sum fun i => (PolyFn.const _ _).mul
    (PolyFn.prod fun j => expose_poly e.thin e.closed (e.fit i j) _)

omit [DecidableEq K] [Fintype Q] in
theorem act_term (g f : Change) (l : retained A g r = changes r f)
    (u : Data (edges A S) F) (i : Q) :
    repeated r (e.face (move g u) i) =
      repeated r (fun j => across (changes r f) *ᵥ e.face u i j) := by
  funext w
  simp only [face,expose_move,l,repeated,Function.comp_apply,OpenProduct.tensor,
    Pi.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,e.cancel,one_mul]

theorem act_build (u : Data (edges A S) F) (g : Change) :
    ∃ b, across (changes (spread K r) b) *ᵥ e.build u = e.build (move g u) := by
  obtain ⟨f,l⟩ := retain_change A r g
  obtain ⟨b,h⟩ := same_change K S f
  refine ⟨b,?_⟩
  rw [build,build,mulVec_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec_smul,e.act_term g f l,repeated_move r _ (h r)]

end Expansion
end Holant.Layout.Network.Faces
