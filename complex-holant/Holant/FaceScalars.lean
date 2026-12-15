import Holant.FaceLines

/-!
# Scalar changes of basis on line sectors

The labels at the two ends of a line are still independent. Their
scalars will cancel across sheets with the same multiset of labels.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Network.Faces
open Classical Replica Residual Strand Frozen
variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {x y : Data R N} {t : Choice N} {c : Closed R N}
variable {M U : Type} [Fintype M] [Fintype U] {A : M → Edge} {S : U → Edge}
    {l : Profile A} {r : Profile S}

def scalar (S : U → Edge) (g : Change) (m : M) (u : (A m).sectors.I) (b : Bool) :=
  let v : (A m).sectors.V u := Classical.arbitrary _
  g.matrix ((small (edges A S) (.inl m) u).side b) v v

def charge (S : U → Edge) (g : Change) (l : Profile A) :=
  ∏ m, ∏ b, scalar (A := A) S g m (l (m,b)) b

def retained (A : M → Edge) (g : Change) (r : Profile S) (p : U × Bool) : Sq (Space r p) :=
  g.matrix ((small (edges A S) (.inr p.1) (r p)).side p.2)

theorem scalar_cancel (a : Thin A) (S : U → Edge) (g : Change) (m : M) (u : (A m).sectors.I) :
    (∏ b, scalar (A := A) S g m u b) = 1 := by
  let v : (A m).sectors.V u := Classical.arbitrary _
  let f : Bundle ((A m).sectors.V u) := small (edges A S) (.inl m) u
  have e := congrArg (fun M => M v v) (g.dual f)
  let : Unique ((A m).sectors.V u) := ⟨⟨v⟩,fun i => (a m u).elim i v⟩
  rw [Fintype.prod_bool]
  simp only [Matrix.mul_apply,transpose_apply,one_apply,ite_eq_left,Fintype.sum_unique] at e
  exact e

theorem trim_entry (a : Thin A) (g : Change) (l : Profile A) (r : Profile S)
    (u v : Bounds r) :
    across (changes (mixed l r) g) (trim a l r u) (trim a l r v) =
      charge S g l * across (retained A g r) u v := by
  simp only [across,of_apply,Fintype.prod_prod_type,Fintype.prod_sum_type]
  rfl

variable [DecidableEq M] [DecidableEq U]

theorem trim_move (a : Thin A) (g : Change) (l : Profile A) (r : Profile S)
    (v : Bounds (mixed l r) → ℂ) :
    (across (changes (mixed l r) g) *ᵥ v) ∘ trim a l r =
      charge S g l • (across (retained A g r) *ᵥ (v ∘ trim a l r)) := by
  funext u
  rw [Function.comp_apply,mulVec,dotProduct,← (trim a l r).sum_comp,Pi.smul_apply,
    smul_eq_mul,mulVec,dotProduct,Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => by rw [trim_entry,mul_assoc]; rfl

end Holant.Layout.Network.Faces
