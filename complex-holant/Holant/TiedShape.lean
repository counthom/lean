import Holant.TiedGrid

/-!
# A grouping of one vertex and a selected single-copy slot

A slot that is kept separate has its own update operation. All
other coordinates may be grouped, in any order.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Tied
open Classical Replica Residual
variable {I K T : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
    [Fintype T] [DecidableEq T]
    {U : I → Type} [∀ j, Fintype (U j)] [∀ j, DecidableEq (U j)]
    {V : T → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    {u : ∀ i, Bundle (U i)} {v : ∀ z, Bundle (V z)}
    {r : Scheme K} {Γ Δ : Menu}

structure Shape (r : Scheme K) (u : ∀ i, Bundle (U i)) (v : ∀ z, Bundle (V z)) where
  grid : (∀ a, Grid K U a) ≃ (∀ z, V z)
  law : ∀ {X : Type} (f : X → ∀ a, Grid K U a),
    (∑ z, Layout.marks (v z) (fun x => grid (f x) z)) =
      (∑ i, Layout.marks (u i) (fun z : X × K => f z.1 (z.2,i))).bind (replace r)

variable (d : Shape r u v)

def Shape.single (k : K) (i : I) (j : T) (e : U i ≃ V j) :=
  ∀ z, d.grid z j = e (z (k,i)) ∧ ∀ b,
    d.grid (Function.update z (k,i) b) = Function.update (d.grid z) j (e b)

def Shape.lift (x : (∀ i, U i) → ℂ) := repeatOn K x ∘ d.grid.symm

theorem Shape.kernel_lift (x y : (∀ i, U i) → ℂ) {k : K} {i : I} {j : T}
    {e : U i ≃ V j} (s : d.single k i j e) :
    kernel j (d.lift x) (d.lift y) =
      (kernel i x y).trace ^ Fintype.card (Neighbour k) •
        (kernel i x y).submatrix e.symm e.symm := by
  change _ = ((kernel i x y).trace ^ Fintype.card (Neighbour k) • kernel i x y).submatrix e.symm e.symm
  rw [← kernel_repeat]
  ext a b
  rw [submatrix_apply,kernel,kernel,of_apply,of_apply,← d.grid.sum_comp]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [entry,entry,Shape.lift,Shape.lift,Function.comp_apply,Function.comp_apply,
    Equiv.symm_apply_apply,(s z).1,
    ← show d.grid (Function.update z (k,i) (e.symm b)) =
      Function.update (d.grid z) j b by rw [(s z).2,Equiv.apply_symm_apply],
    Equiv.symm_apply_apply]
  simp only [← e.eq_symm_apply]

end Holant.Layout.Tied
