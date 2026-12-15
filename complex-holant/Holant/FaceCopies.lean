import Holant.FaceDetect

/-! # The whole retained boundary in sheet order -/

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

abbrev copies (K : Type) (S : U → Edge) := fun j : K × U => S j.2

def spread (K : Type) (r : Profile S) : Profile (copies K S) :=
  fun p => r (p.1.2,p.2)

def flatten (K : Type) (r : Profile S) : Bounds (spread K r) ≃ (K → Bounds r) where
  toFun x j p := x ((j,p.1),p.2)
  invFun y p := y p.1.1 (p.1.2,p.2)
  left_inv _ := rfl
  right_inv _ := rfl

def repeated (r : Profile S) (v : K → Bounds r → ℂ) : Bounds (spread K r) → ℂ :=
  OpenProduct.tensor v ∘ flatten K r

omit [DecidableEq U] in
theorem same_change (K : Type) [Fintype K] (S : U → Edge) (g : Change) :
    ∃ f : Change, ∀ (r : Profile S) (i : K × U) (b : Bool),
      changes (spread K r) f (i,b) = changes r g (i.2,b) := by
  obtain ⟨f,h⟩ := prescribe (copies K S)
    (fun p t b => g.matrix ((small S p.2 t).side b)) (fun p t => g.cancel _)
  exact ⟨f,fun r i b => h i _ b⟩

theorem repeated_move (r : Profile S) (v : K → Bounds r → ℂ)
    {f g : Change} (e : ∀ (i : K × U) (b : Bool),
      changes (spread K r) f (i,b) = changes r g (i.2,b)) :
    across (changes (spread K r) f) *ᵥ repeated r v =
      repeated r (fun j => across (changes r g) *ᵥ v j) := by
  let L := across (changes r g)
  have w : across (changes (spread K r) f) =
      (across (fun _ : K => L)).submatrix (flatten K r) (flatten K r) := by
    ext x y
    simp only [L,across,submatrix_apply,of_apply,Fintype.prod_prod_type,e]
    rfl
  rw [w,repeated,submatrix_mulVec_equiv,Function.comp_assoc,Equiv.self_comp_symm,
    Function.comp_id,OpenProduct.act]
  rfl

end Holant.Layout.Network.Faces
