import Holant.Expose

/-!
# Sector equality and its coefficient field

An entry of a sector projector is an eigenvalue of a slice of the equality
test. Thus the rule exposing all sectors never requires a field extension.
-/
open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Holant
open Classical

variable {A B I J U V : Type} {k : Subfield ℂ}

theorem sum_kron [Fintype I] (T : I → Matrix A U ℂ) (M : Matrix B V ℂ) :
    (∑ i, T i) ⊗ₖ M = ∑ i, T i ⊗ₖ M := by
  ext
  simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

theorem kron_sum [Fintype I] (M : Matrix A U ℂ) (T : I → Matrix B V ℂ) :
    M ⊗ₖ (∑ i, T i) = ∑ i, M ⊗ₖ T i := by
  ext
  simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

variable [Fintype A] [Fintype I]

theorem Over.eigen [IsAlgClosed k] {M N : Sq A} (h : Over k M) (hn : N ≠ 0)
    {z : ℂ} (e : M * N = z • N) : z ∈ k := by
  let T : Matrix A A k := Matrix.of fun i j => ⟨M i j, h i j⟩
  apply root_mem (charpoly_monic T).ne_zero
  rw [← charpoly_map, show T.map k.subtype = M by rfl, ← mem_spectrum_iff_isRoot_charpoly,
    spectrum.mem_iff]
  intro hu
  apply hn
  apply hu.mul_right_inj.mp
  rw [Matrix.mul_zero, Matrix.sub_mul, Algebra.algebraMap_eq_smul_one,
    Matrix.smul_mul, Matrix.one_mul, e, sub_self]

namespace Sectors

variable (q : Sectors A I)

theorem diag (x : I) : q.proj x * q.proj x = q.proj x := by rw [q.disjoint, ite_eq_left rfl]

theorem orth {x y : I} (h : x ≠ y) : q.proj x * q.proj y = 0 := by
  rw [q.disjoint,ite_eq_right h]

theorem over [IsAlgClosed k] (h : Over k (agreement q.proj)) (x : I) : Over k (q.proj x) := by
  intro i j
  let M := ∑ y, q.proj y i j • q.proj y
  have hm : Over k M := by
    intro a b
    simpa only [M,agreement,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,kroneckerMap_apply] using
      h (i,a) (j,b)
  apply hm.eigen (q.nonzero x)
  unfold M
  rw [Matrix.sum_mul, Fintype.sum_eq_single x]
  · rw [Matrix.smul_mul,q.diag]
  · intro y hy
    rw [Matrix.smul_mul,q.orth hy,smul_zero]

theorem agreement_mul (x) : agreement q.proj * (q.proj x ⊗ₖ q.proj x) = q.proj x ⊗ₖ q.proj x := by
  rw [agreement, Matrix.sum_mul, Fintype.sum_eq_single x]
  · rw [← mul_kronecker_mul, q.diag]
  · intro y hy
    rw [← mul_kronecker_mul, q.orth hy, zero_kronecker]

theorem agreement_proj (h : ∀ i, (q.proj i).IsHermitian) : OrthProj (agreement q.proj) := by
  constructor
  · unfold IsHermitian agreement
    simp only [conjTranspose_sum, conjTranspose_kronecker, (h _).eq]
  · conv_lhs => arg 2; unfold agreement
    rw [Matrix.mul_sum]
    simp only [q.agreement_mul]
    rfl

end Sectors

variable [Fintype B] [DecidableEq A] [DecidableEq B]
  {F : I → Matrix B A ℂ} {P : Sq A} {Q : Sq B}

namespace SectorAtoms

variable (d : SectorAtoms F P Q)

def e (x : d.X) : Sq A := ∑ i, d.p x i

theorem e_herm (x) : (d.e x).IsHermitian := by
  simp only [IsHermitian,e,conjTranspose_sum,(d.atom _ _).proj.herm.eq]

theorem ep (x i) : d.e x * d.p x i = d.p x i := by
  rw [e,Matrix.sum_mul,Fintype.sum_eq_single i,(d.atom x i).proj.idem]
  intro j hj
  exact d.orth _ _ _ _ (by simpa using hj)

theorem e_mul (x y) : d.e x * d.e y = if x = y then d.e x else 0 := by
  split
  · subst y
    conv_lhs => arg 2; unfold e
    rw [Matrix.mul_sum]
    simp only [d.ep]
    rfl
  · rename_i h
    rw [e,e,Matrix.sum_mul]
    exact Finset.sum_eq_zero fun _ _ => by
      rw [Matrix.mul_sum]
      exact Finset.sum_eq_zero fun _ _ => d.orth _ _ _ _ (by simp [h])

theorem e_ne (x) : d.e x ≠ 0 := by
  intro h
  have he := d.ep x (d.s₀ x)
  rw [h,Matrix.zero_mul] at he
  exact (d.atom _ _).ne he.symm

def sectors : Sectors A d.X :=
  ⟨d.e,d.e_ne,d.e_mul,by
    unfold e
    rw [d.total]
    ext i j; simp [one_apply]⟩

theorem e_proj (x) : OrthProj (d.e x) := ⟨d.e_herm x,d.sectors.diag x⟩

theorem nonempty [Nonempty A] : Nonempty d.X := by
  by_contra! h
  have hz := d.total
  rw [Fintype.sum_empty] at hz
  exact zero_ne_one hz

end SectorAtoms

end Holant
