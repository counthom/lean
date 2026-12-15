import Holant.Mode

/-!
# Matrix coordinates for completely positive maps

Superoperators are ordinary matrices with two input and two output
indices. Our vectorization is row-major, as in the inverse realignment
in the paper. Hilbert–Schmidt adjunction is conjugate transposition.
-/

open Matrix
open scoped Kronecker ComplexOrder MatrixOrder
noncomputable section
namespace Holant
open Classical

variable {A B C I J : Type}

abbrev Super (A B : Type) := Matrix (B × B) (A × A) ℂ
def flat (X : Sq A) : A × A → ℂ := fun i => X i.1 i.2
def square (x : A × A → ℂ) : Sq A := Matrix.of fun i j => x (i,j)

@[simp] theorem flat_square (x : A × A → ℂ) : flat (square x) = x := rfl
@[simp] theorem square_flat (X : Sq A) : square (flat X) = X := rfl
theorem flat_injective : Function.Injective (flat (A := A)) := fun _ _ h => congrArg square h

@[simp] theorem flat_zero : flat (0 : Sq A) = 0 := rfl
@[simp] theorem flat_add (X Y : Sq A) : flat (X + Y) = flat X + flat Y := rfl
@[simp] theorem flat_smul (c : ℂ) (X : Sq A) : flat (c • X) = c • flat X := rfl
@[simp] theorem flat_sum (s : Finset I) (F : I → Sq A) :
    flat (∑ i ∈ s, F i) = ∑ i ∈ s, flat (F i) := by
  ext i
  simp [flat, Matrix.sum_apply]

def act [Fintype A] (T : Super A B) (X : Sq A) : Sq B := square (T *ᵥ flat X)

section Action
variable [Fintype A]

@[simp] theorem flat_act (T : Super A B) (X : Sq A) :
    flat (act T X) = T *ᵥ flat X := rfl

theorem super_ext {T W : Super A B} (h : ∀ X, act T X = act W X) : T = W := by
  apply Matrix.ext_of_mulVec_single
  intro i
  exact congrArg flat (h (square (Pi.single i 1)))

@[simp] theorem act_one [DecidableEq A] (X : Sq A) : act 1 X = X := by
  apply flat_injective; simp

@[simp] theorem act_zero (T : Super A B) : act T 0 = 0 := by
  apply flat_injective; simp

theorem act_add (T : Super A B) (X Y : Sq A) :
    act T (X + Y) = act T X + act T Y := by
  apply flat_injective; simp [mulVec_add]

theorem act_sub (T : Super A B) (X Y : Sq A) :
    act T (X - Y) = act T X - act T Y := by
  apply flat_injective
  change T *ᵥ (flat X - flat Y) = T *ᵥ flat X - T *ᵥ flat Y
  rw [mulVec_sub]

theorem act_smul (T : Super A B) (z : ℂ) (X : Sq A) :
    act T (z • X) = z • act T X := by
  apply flat_injective; simp [mulVec_smul]

theorem act_sum (T : Super A B) (s : Finset I) (F : I → Sq A) :
    act T (∑ i ∈ s, F i) = ∑ i ∈ s, act T (F i) := by
  apply flat_injective; simp [mulVec_sum]

theorem sum_act (s : Finset I) (T : I → Super A B) (X : Sq A) :
    act (∑ i ∈ s, T i) X = ∑ i ∈ s, act (T i) X := by
  apply flat_injective; simp [sum_mulVec]

theorem act_mul [Fintype B] (T : Super B C) (G : Super A B) (X : Sq A) :
    act (T * G) X = act T (act G X) := by
  apply flat_injective; simp [mulVec_mulVec]

theorem act_kron (L R : Matrix B A ℂ) (X : Sq A) :
    act (L ⊗ₖ R) X = L * X * Rᵀ := by
  apply flat_injective
  change (L ⊗ₖ R) *ᵥ Xᵀ.vec = (L * X * Rᵀ)ᵀ.vec
  rw [kronecker_mulVec_vec, transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]

theorem flat_inner (X Y : Sq A) :
    star (flat X) ⬝ᵥ flat Y = (Xᴴ * Y).trace := by
  simp only [flat, dotProduct, Fintype.sum_prod_type, trace, diag_apply,
    mul_apply, conjTranspose_apply, Pi.star_apply]
  rw [Finset.sum_comm]

theorem act_adjoint [Fintype B] (T : Super A B) (X : Sq A) (Y : Sq B) :
    ((act T X)ᴴ * Y).trace = (Xᴴ * act Tᴴ Y).trace := by
  rw [← flat_inner, ← flat_inner, flat_act, flat_act, star_mulVec, dotProduct_mulVec]

theorem continuous_act (X : Sq A) : Continuous (fun T : Super A B => act T X) := by
  apply continuous_matrix
  intro i j
  exact (continuous_apply (i,j)).comp (continuous_id'.matrix_mulVec continuous_const)

end Action

/-- Two-sided action of a single Kraus operator. -/
def sandwich (F : Matrix B A ℂ) : Super A B := F ⊗ₖ Fᴴᵀ

@[simp] theorem act_sandwich [Fintype A] (F : Matrix B A ℂ) (X : Sq A) :
    act (sandwich F) X = F * X * Fᴴ := by rw [sandwich, act_kron, transpose_transpose]

theorem sandwich_entry (F : Matrix B A ℂ) (i j : B) (a b : A) :
    sandwich F (i,j) (a,b) = F i a * star (F j b) := rfl

theorem sandwich_adj (F : Matrix B A ℂ) : (sandwich F)ᴴ = sandwich Fᴴ := by
  ext ⟨i,j⟩ ⟨a,b⟩
  simp only [conjTranspose_apply, sandwich_entry, star_mul, star_star]
  rw [mul_comm]

theorem sandwich_mul [Fintype B] (G : Matrix C B ℂ) (F : Matrix B A ℂ) :
    sandwich (G * F) = sandwich G * sandwich F := by
  rw [sandwich, conjTranspose_mul, transpose_mul, mul_kronecker_mul]
  rfl

/-- The superoperator of a finite Kraus family. -/
def kraus [Fintype I] (F : I → Matrix B A ℂ) : Super A B := ∑ i, sandwich (F i)

def adjFamily (F : I → Matrix B A ℂ) : I → Matrix A B ℂ := fun i => (F i)ᴴ

section Kraus
variable [Fintype I] (F : I → Matrix B A ℂ)

theorem kraus_entry (i j : B) (a b : A) :
    kraus F (i,j) (a,b) = ∑ r, F r i a * star (F r j b) := by
  simp only [kraus, Matrix.sum_apply, sandwich_entry]

theorem kraus_adj : (kraus F)ᴴ = kraus (adjFamily F) := by
  simp only [kraus, adjFamily, conjTranspose_sum, sandwich_adj]

theorem act_kraus [Fintype A] (X : Sq A) :
    act (kraus F) X = ∑ i, F i * X * (F i)ᴴ := by
  simp only [kraus, sum_act, act_sandwich]

theorem kraus_comp [Fintype J] [Fintype B] (G : J → Matrix C B ℂ) :
    kraus G * kraus F = kraus (fun p : J × I => G p.1 * F p.2) := by
  simp only [kraus, Fintype.sum_prod_type, sandwich_mul, Matrix.sum_mul, Matrix.mul_sum]
  rw [Finset.sum_comm]

theorem kraus_star [Fintype A] (X : Sq A) :
    act (kraus F) Xᴴ = (act (kraus F) X)ᴴ := by
  simp only [act_kraus, conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc]

theorem kraus_preserves : ∀ i j k l, star (kraus F (j,i) (l,k)) = kraus F (i,j) (k,l) := by
  intro i j k l
  simp only [kraus_entry, star_sum, star_mul, star_star]

theorem kraus_sandwich [Fintype B] [Fintype A] (V : Sq B) (U : Sq A) :
    sandwich V * kraus F * sandwich U = kraus (fun i => V * F i * U) := by
  simp only [kraus, sandwich_mul, Matrix.sum_mul, Matrix.mul_sum]

theorem kraus_psd [Fintype A] [Fintype B] {X : Sq A} (h : X.PosSemidef) :
    (act (kraus F) X).PosSemidef := by
  rw [act_kraus, ← nonneg_iff_posSemidef]
  exact Finset.sum_nonneg fun i _ => (h.mul_mul_conjTranspose_same _).nonneg

end Kraus

/-- Realignment of a two-wire positive gate as a map on matrices.
The first wire has the transposed convention for its marginal. -/
def transfer (R : Sq (A × B)) : Super A B :=
  Matrix.of fun p q => R (q.1,p.1) (q.2,p.2)

theorem transfer_injective : Function.Injective (transfer (A := A) (B := B)) := by
  intro X Y h
  ext ⟨a,b⟩ ⟨c,d⟩
  exact congrArg (fun M => M (b,d) (a,c)) h

def slices (M : Matrix (A × B) I ℂ) (i : I) : Matrix B A ℂ :=
  Matrix.of fun b a => M (a,b) i

theorem transfer_gram [Fintype I] (M : Matrix (A × B) I ℂ) :
    transfer (M * Mᴴ) = kraus (slices M) := by
  ext ⟨b,d⟩ ⟨a,c⟩
  simp only [transfer, of_apply, mul_apply, conjTranspose_apply, kraus_entry, slices]

theorem transfer_pos [Fintype A] [Fintype B] {R : Sq (A × B)} (h : R.PosSemidef) :
    transfer R = kraus (slices (CFC.sqrt R)) := by
  rw [← transfer_gram, (CFC.sqrt_nonneg R).posSemidef.isHermitian.eq, ← sq,
    CFC.sq_sqrt _ h.nonneg]

end Holant
