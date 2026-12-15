import Holant.JetTransfer

/-!
# Correcting a copy multiplication without a chosen unit

Use just the left multiplication matrices. If the off-diagonal entries
lie in an ideal, the Gram matrix and triple traces depend only on the
diagonal entries modulo the square of that ideal.
-/

open Matrix
noncomputable section
namespace Holant.Jets
open Classical

abbrev Letters (A R : Type) := A → Matrix A A R

namespace Multiplication
variable {A R S : Type} [Fintype A] [DecidableEq A] [CommRing R] [CommRing S]

def copy (A R : Type) [DecidableEq A] [CommRing R] : Letters A R :=
  fun i => diagonal (fun j => if j = i then 1 else 0)

def gram (L : Letters A R) := of fun i j => (L i * L j).trace
def cube (L : Letters A R) : Letters A R :=
  fun i => of fun k j => (L i * L j * L k).trace
def diagTable (L : Letters A R) : Matrix A A R := of fun i j => L j i i
def column (H : Matrix A A R) (i : A) := diagonal (fun j => H j i)
def conj (U V : Matrix A A R) (L : Letters A R) : Letters A R :=
  fun i => V * L i * U

def image (f : R →+* S) (L : Letters A R) : Letters A S :=
  fun i => f.mapMatrix (L i)

omit [Fintype A] in
theorem diag_copy : diagTable (copy A R) = 1 := by
  ext i j
  simp [diagTable,copy,one_apply]

theorem gram_copy : gram (copy A R) = 1 := by
  ext i j
  simp only [gram,of_apply,copy,diagonal_mul_diagonal,trace_diagonal,one_apply]
  by_cases h : i = j
  · subst j
    simp
  simp [h,Ne.symm h]

theorem cube_copy : cube (copy A R) = copy A R := by
  funext i
  ext j k
  simp only [copy,cube,of_apply,diagonal_mul_diagonal,trace_diagonal,diagonal_apply]
  by_cases h : j = k
  · subst k
    simp [mul_ite,eq_comm]
  simp [mul_ite,h]

theorem gram_image (f : R →+* S) (L : Letters A R) :
    f.mapMatrix (gram L) = gram (image f L) := by
  ext i j
  change f ((L i * L j).trace) = (f.mapMatrix (L i) * f.mapMatrix (L j)).trace
  rw [← map_mul]
  simp only [trace,map_sum]; rfl

theorem cube_image (f : R →+* S) (L : Letters A R) :
    image f (cube L) = cube (image f L) := by
  funext i
  ext j k
  change f ((L i * L k * L j).trace) =
    (f.mapMatrix (L i) * f.mapMatrix (L k) * f.mapMatrix (L j)).trace
  rw [← map_mul,← map_mul]
  simp only [trace,map_sum]; rfl

theorem diag_image (f : R →+* S) (L : Letters A R) :
    f.mapMatrix (diagTable L) = diagTable (image f L) := rfl

theorem conj_image (f : R →+* S) (L : Letters A R) (U V : Matrix A A R) :
    image f (conj U V L) = conj (f.mapMatrix U) (f.mapMatrix V) (image f L) := by
  funext i
  simp only [image,conj,map_mul]

theorem trace_conj {U V : Matrix A A R} (h : U*V = 1) (X : Matrix A A R) :
    (V * X * U).trace = X.trace := by rw [trace_mul_comm,← Matrix.mul_assoc,h,Matrix.one_mul]

theorem gram_conj {U V : Matrix A A R} (h : U*V = 1) (L : Letters A R) :
    gram (conj U V L) = gram L := by
  ext i j
  simp only [gram,conj,of_apply,← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ U V,h,Matrix.mul_one,Matrix.mul_assoc V,trace_conj h]

theorem cube_conj {U V : Matrix A A R} (h : U*V = 1) (L : Letters A R) :
    cube (conj U V L) = cube L := by
  funext i
  ext j k
  simp only [cube,conj,of_apply,← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ U V,h,Matrix.mul_one,Matrix.mul_assoc _ U V,h,Matrix.mul_one,
    Matrix.mul_assoc V,Matrix.mul_assoc V,trace_conj h]

end Multiplication
end Holant.Jets
