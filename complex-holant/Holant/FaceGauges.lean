import Holant.FaceScalars

/-! # Independent changes of basis on the retained sectors -/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Strand Frozen
variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {x y : Data R N} {t : Choice N} {c : Closed R N}
variable {M U : Type} [Fintype M] [Fintype U] {A : M → Edge} {S : U → Edge}
    {l : Profile A} {r : Profile S}

theorem prescribe (R : E → Edge) (L : ∀ e i, Bool → Sq ((R e).sectors.V i))
    (h : ∀ e i, (L e i false)ᵀ * L e i true = 1) :
    ∃ g : Change, ∀ e i b, g.matrix ((small R e i).side b) = L e i b := by
  obtain ⟨g,p,n⟩ := assign_matrices (W := localType R)
    (fun z => L z.1 z.2 true) (fun z => (L z.1 z.2 false)ᵀ) (fun z => h z.1 z.2)
  refine ⟨g,fun e i b => ?_⟩
  cases b
  · have f := n ⟨e,i⟩
    rw [transpose_transpose] at f
    exact f
  exact p ⟨e,i⟩

theorem retain_change (A : M → Edge) (r : Profile S) (g : Change) :
    ∃ f : Change, retained A g r = changes r f := by
  obtain ⟨f,h⟩ := prescribe S (fun u i b => g.matrix ((small (edges A S) (.inr u) i).side b))
    (fun u i => g.cancel _)
  exact ⟨f,funext fun p => (h p.1 (r p) p.2).symm⟩

def ignoreLines (A : M → Edge) (S : U → Edge) (g : Change) :
    ∀ e i, Bool → Sq (((edges A S) e).sectors.V i)
  | .inl _,_,_ => 1
  | .inr u,i,b => g.matrix ((small S u i).side b)

theorem extend_change (l : Profile A) (r : Profile S) (g : Change) :
    ∃ f : Change, charge S f l = 1 ∧ retained A f r = changes r g := by
  obtain ⟨f,h⟩ := prescribe (edges A S) (ignoreLines A S g) (by
    rintro (m|u) i
    · change (1 : Sq ((edges A S (.inl m)).sectors.V i))ᵀ * (1 : Sq ((edges A S (.inl m)).sectors.V i)) = 1
      rw [transpose_one,Matrix.one_mul]
    exact g.cancel _)
  refine ⟨f,?_,funext fun p => h (.inr p.1) (r p) p.2⟩
  apply Finset.prod_eq_one
  intro m _
  apply Finset.prod_eq_one
  intro b _
  dsimp only [scalar]
  erw [h,ignoreLines,one_apply,ite_eq_left rfl]

end Holant.Layout.Network.Faces
