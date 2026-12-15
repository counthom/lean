import Holant.PhaseMatching

/-! # Dummy matching on physical wires of equal type and sector -/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant.Measurement.Closing
open Classical Residual

variable {E M : Type} [Fintype E] [DecidableEq E] {V L : E → Type}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Fintype (L i)]
variable {B : E → Type}
    {D : ∀ i, B i → Type} [∀ i b, Fintype (D i b)] [∀ i b, DecidableEq (D i b)]
    (S : ∀ i, Corners (V i) (D i)) (b : ∀ i, B i)

variable (σ : Equiv.Perm E) (same : ∀ i, count V (σ i) = count V i)
    (other : ∀ i, count (subspace D b) (σ i) = count (subspace D b) i)

omit [∀ i, DecidableEq (V i)] in
theorem collapse_dummy (h : Preserves σ same other (fun i => (S i).read (b i))) :
    (place S b)ᵀ * dummy V σ same * (takeOut S b)ᵀ = dummy _ σ other := by
  rw [Matrix.mul_assoc,takeOut,commute _ _ _ _ h,← Matrix.mul_assoc,
    ← transpose_mul,show across (fun i => (S i).read (b i)) * place S b = 1 from
      take_place S b,transpose_one,Matrix.one_mul]

omit [∀ i, DecidableEq (V i)] in
theorem physical_dummy (h : Preserves σ same other (fun i => (S i).read (b i))) (T : Open V) :
    restrict (fun i => (S i).matrixSpace) b (auxiliary T (dummy _ σ same)) =
      auxiliary (restrict S b T) (dummy _ σ other) := by
  rw [restrict_auxiliary,collapse_dummy S b σ same other h]

section Types
variable {I : Type} (X Y : I → Type) [∀ j, Fintype (X j)] [∀ j, Fintype (Y j)]
    (t : E → I) (ht : ∀ i, t (σ i) = t i)

include ht in
omit [Fintype E] [DecidableEq E] in
theorem sizes (i : E) : count (fun l => X (t l)) (σ i) = count (fun l => X (t l)) i :=
  congrArg (count X) (ht i)

omit [Fintype E] [DecidableEq E] in
theorem typed (R : ∀ i, Matrix (Y i) (X i) ℂ) :
    Preserves (U := fun i => Y (t i)) (V := fun i => X (t i)) σ
      (sizes σ X t ht) (sizes σ Y t ht) (fun i => R (t i)) := by
  have he (j l : I) (e : j = l) (x : Y j) (y : X j) :
      R l ((Fintype.equivFin (Y l)).symm (Fin.cast (congrArg (count Y) e) (Fintype.equivFin _ x)))
        ((Fintype.equivFin (X l)).symm (Fin.cast (congrArg (count X) e) (Fintype.equivFin _ y))) =
        R j x y := by
    subst l
    simp
  exact fun i x y => he _ _ (ht i) x y

end Types
end Holant.Measurement.Closing
