import Holant.PhaseEvaluation

/-!
# Restricting arbitrary open networks to the selected sectors

Both conversions are used at their physical ends. The restrictions
sum to the initial value and commute with arbitrary edge insertions.
-/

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

abbrev subspace (D : ∀ i, B i → Type) (b : ∀ i, B i) := fun i => D i (b i)

def place := across (fun i => (S i).put (b i))
def takeOut := across (fun i => (S i).read (b i))

def restrict (T : Open V) : Open (subspace D b) := takeOut S b * T * place S b

def insertions (U : ∀ i, Sq (D i (b i))) := fun i => (S i).into (b i) (U i)

omit [∀ i, DecidableEq (V i)] [∀ i b, Fintype (D i b)] in
theorem take_place : takeOut S b * place S b = 1 := by
  rw [takeOut,place,across_mul]
  simp only [fun i => (S i).same (b i),across_one]

omit [∀ i, DecidableEq (V i)] in
theorem contraction (T : Open V) (U : ∀ i, Sq (D i (b i))) :
    close T (insertions S b U) = close (restrict S b T) U := by
  have he : across (insertions S b U) = place S b * across U * takeOut S b := by
    rw [place,takeOut,across_mul,across_mul]
    rfl
  rw [close,he,close,restrict,← Matrix.mul_assoc,trace_mul_comm _ (takeOut S b)]
  simp only [Matrix.mul_assoc]

omit [∀ i, DecidableEq (V i)] in
theorem projected (T : Open V) :
    close T (fun i => (S i).into (b i) 1) = (restrict S b T).trace := by
  have he := contraction S b T (fun _ => 1)
  simp only [close,across_one,Matrix.mul_one] at he
  exact he

theorem sector_sum [∀ i, Fintype (B i)] (ht : ∀ i, ∑ j, (S i).into j 1 = 1) (T : Open V) :
    ∑ b, (restrict S b T).trace = T.trace := by
  let P : Lines V B := fun i j => (S i).into j 1
  refine (Finset.sum_congr rfl fun b _ => (projected S b T).symm).trans ?_
  refine (close_sum T P).trans ?_
  simp only [P,ht,close,across_one,Matrix.mul_one]

omit [∀ i, DecidableEq (V i)] [∀ i, Fintype (L i)] in
theorem physical_term (T : Open V) (P : Lines (subspace D b) L) (x y : Boundary L) :
    term T (fun i j => (S i).into (b i) (P i j)) x y = term (restrict S b T) P x y := by
  simp only [term,Corners.into_mul]
  exact contraction S b T _

end Holant.Measurement.Closing
