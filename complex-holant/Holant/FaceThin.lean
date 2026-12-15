import Holant.FaceGauges

/-! # The exposed residual tensor after removing line coordinates -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Strand Frozen
variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {x y : Data R N} {t : Choice N} {c : Closed R N}
variable {M U : Type} [Fintype M] [Fintype U] {A : M → Edge} {S : U → Edge}
    {l : Profile A} {r : Profile S}
variable {F : X → Node (edges A S)} {γ : Closed (edges A S) F}
    {u : Data (edges A S) F} {τ : Choice F}

variable [DecidableEq M] [DecidableEq U]

theorem Robust.drop (a : Thin A) {v : Bounds (mixed l r) → ℂ}
    (m : Robust (mixed l r) v) : Robust r (v ∘ trim a l r) := by
  intro w q p L h
  let e := trim a l r
  have g : Orbit (mixed l r) v (w ∘ e.symm) := by
    refine zClosure_map (F := fun u => u ∘ e.symm) (c := id) (d := id)
      (fun z => PolyFn.var id (e.symm z)) q ?_
    rintro _ ⟨f,rfl⟩
    obtain ⟨g,b,y⟩ := extend_change l r f
    refine mem_zClosure ⟨g,?_⟩
    funext z
    obtain ⟨x,rfl⟩ := e.surjective z
    have d := trim_move a g l r v
    rw [b,y,one_smul] at d
    rw [Function.comp_apply,Equiv.symm_apply_apply]
    exact congrFun d x
  apply m _ g (keep p) L
  have y := trim_axis a l r p L (w ∘ e.symm)
  have f : (w ∘ e.symm) ∘ trim a l r = w := by
    rw [Function.comp_assoc,show e.symm ∘ trim a l r = id from e.symm_comp_self,Function.comp_id]
  rw [f,h] at y
  funext z
  obtain ⟨x,rfl⟩ := e.surjective z
  exact (congrFun y x).symm

def expose (a : Thin A) (γ : Closed (edges A S) F) (h : Fits τ (mixed l r))
    (u : Data (edges A S) F) := sample γ h u ∘ trim a l r

theorem expose_move (a : Thin A) (γ : Closed (edges A S) F) (h : Fits τ (mixed l r))
    (g : Change) (u : Data (edges A S) F) :
    expose a γ h (move g u) = charge S g l • (across (retained A g r) *ᵥ expose a γ h u) := by
  rw [expose,sample_move,trim_move]
  rfl

theorem expose_robust {k k' : Subfield ℂ} {Γ : Menu} {v : Data (edges A S) F}
    (a : Thin A) (h : Fits τ (mixed l r)) (m : Minimum k k' Γ (edges A S) F u v)
    (f : Regular v) (q : γ.Admissible v τ) : Robust r (expose a γ h u) :=
  (sample_robust m f q h).drop a

end Holant.Layout.Network.Faces
