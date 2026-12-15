import Holant.TwistShift

/-! # Reindexing sheets at edges with different sector alphabets -/

open Matrix
noncomputable section
namespace Holant.Measurement.Shift
open Classical Function Equiv Residual.Scaling.Words
variable {E K B : Type} [Fintype E] [DecidableEq E] [Fintype K]
    {σ : Perm E} {s : Finset E} {b : E → B} (same : ∀ i, b (σ i) = b i)
variable (V : B → Type)

def castBack {a c : B} (h : a = c) : V a ≃ V c := Equiv.cast (congrArg V h)

def pull : Perm (∀ i, V (b i)) :=
  (Equiv.piCongr (W := fun i => V (b i)) (Z := fun i => V (b i)) σ
    (fun i => (castBack V (same i)).symm)).symm

omit [Fintype E] [DecidableEq E] in
theorem pull_apply (x : ∀ i, V (b i)) (i : E) :
    pull same V x i = castBack V (same i) (x (σ i)) := rfl

def reorder (v : E → Type) (π : E → Perm K) : Perm (K → ∀ i, v i) where
  toFun x j i := x (π i j) i
  invFun x j i := x ((π i).symm j) i
  left_inv x := by funext j i; simp only [Equiv.apply_symm_apply]
  right_inv x := by funext j i; simp only [Equiv.symm_apply_apply]

def lifted (π : E → Perm K) : Perm (K → ∀ i, V (b i)) :=
  (reorder (fun i => V (b i)) π).trans (Equiv.piCongrRight (fun _ => pull same V))

theorem diagonal (d : Starts σ s) {x : K → ∀ i, V (b i)}
    (h : lifted same V (byEdge K s) x = x) (j k : K) : x j = x k := by
  let u := fun t i => (⟨b i,x t i⟩ : Σ r, V r)
  have e {a c : B} (l : a = c) (z : V a) : (⟨a,z⟩ : Σ r, V r) = ⟨c,castBack V l z⟩ := by
    subst c
    rfl
  have g (t : K) (i : E) : u (byEdge K s (σ i) t) (σ i) = u t i := by
    refine (e (same i) _).trans ?_
    exact congrArg (Sigma.mk (b i) (β := V)) (congrFun (congrFun h t) i)
  funext i
  exact eq_of_heq (Sigma.mk.inj (constant d u g j k i)).2

end Holant.Measurement.Shift
