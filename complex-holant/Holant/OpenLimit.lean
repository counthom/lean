import Holant.OpenBundle

/-! # The whole open product is a polynomial covariant -/

open Matrix
noncomputable section
namespace Holant.Layout.OpenProduct
open Classical Replica Residual Strand
variable {I : Type} [Fintype I] [DecidableEq I] {U : I → Type} [∀ i, Fintype (U i)]
theorem change_tensor {w : ∀ i, Bundle (U i)}
    (p : Packing w) (g : Change) (v : ∀ i, U i → ℂ) :
    g.run p.slots (tensor v ∘ p.place.symm) =
      tensor (fun i => g.run (w i) (v i)) ∘ p.place.symm := by
  have e := act v (fun i => g.matrix (w i))
  rw [← p.matrix g,submatrix_mulVec_equiv] at e
  funext z
  have h := congrFun e (p.place.symm z)
  rw [Function.comp_apply,Equiv.apply_symm_apply] at h
  simp only [g.run_eq]
  exact h

end Holant.Layout.OpenProduct
end

open Matrix
noncomputable section
namespace Holant.Layout.Network
open Classical Replica Residual
variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k k' : Subfield ℂ} {Γ : Menu} {x y : Data R N} {t : Choice N} {c : Closed R N}

namespace Frozen
open OpenProduct Strand

theorem merge_limit (t : Choice N) (l : InOrbit (Vertex.wire (vertices R N)) x y) :
    InOrbit (Vertex.wire (vertices R (oneNode t))) (merge t x) (merge t y) := by
  refine zClosure_map (F := merge t) (c := cells) (d := cells) ?_ l ?_
  · intro z
    exact PolyFn.prod (v := fun (y : Data R N) i =>
      y ⟨i,t i⟩ ((grouping t).place.symm z.2 i)) fun i =>
        PolyFn.var (cells (U := Vertex.Space (vertices R N))) ⟨⟨i,t i⟩,_⟩
  rintro _ ⟨g,rfl⟩
  exact mem_zClosure ⟨g,funext fun _ => change_tensor (grouping t) g (fun i => x ⟨i,t i⟩)⟩

theorem merge_rescale (t : Choice N) (x : Data R N) (b : X → ℂ) :
    merge t (rescale x b) = rescale (merge t x) (fun _ => ∏ i, b i) := by
  funext i z
  exact Finset.prod_mul_distrib (f := b) (g := fun j => x ⟨j,t j⟩ ((grouping t).place.symm z j))

end Frozen
end Holant.Layout.Network
