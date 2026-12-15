import Holant.AdmitMaps

/-!
# Inner inverses on classical boundaries

We need only the equation M J M = M. This follows from reciprocal
spectral reweighting on the Hermitian matrix M† M.
-/

open Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Holant
open Classical

variable {A B C I : Type} [Fintype A] [Fintype B] [Fintype C]
  {a : Bundle A} {b : Bundle B} {k : Subfield ℂ} {Γ : Menu}

def InnerInverse (M : Matrix A B ℂ) (J : Matrix B A ℂ) : Prop := M * J * M = M

theorem InnerInverse.range {M : Matrix A B ℂ} {J : Matrix B A ℂ} (h : InnerInverse M J)
    (v : B → ℂ) : M *ᵥ J *ᵥ M *ᵥ v = M *ᵥ v := by
  rw [mulVec_mulVec,mulVec_mulVec,h]

theorem InnerInverse.of_gram {M : Matrix A B ℂ} {G : Sq B} (h : InnerInverse (Mᴴ * M) G) :
    InnerInverse M (G * Mᴴ) := by
  unfold InnerInverse at *
  let X := M * (G * Mᴴ) * M - M
  have hx : Mᴴ * X = 0 := by
    unfold X
    rw [Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,
      Matrix.mul_assoc _ Mᴴ M,h,sub_self]
  apply sub_eq_zero.mp
  apply conjTranspose_mul_self_eq_zero.mp
  change Xᴴ * X = 0
  conv_lhs => arg 1; unfold X
  rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,Matrix.sub_mul,
    Matrix.mul_assoc,Matrix.mul_assoc,hx,Matrix.mul_zero,Matrix.mul_zero,sub_zero]

theorem InnerInverse.diagIn [DecidableEq A] (U : unitary (Sq A)) (z : A → ℂ) :
    InnerInverse (Holant.diagIn U z) (Holant.diagIn U (invMonoidWithZeroHom ∘ z)) := by
  rw [InnerInverse,diagIn_mul,diagIn_mul]
  congr 1
  funext i
  change z i * (z i)⁻¹ * z i = z i
  exact mul_inv_mul_cancel _

theorem Admits.inner_hermitian [IsAlgClosed k] [DecidableEq A] {H : Sq A}
    (h : Admits k Γ a a H) (hg : Γ.over k) (hh : H.IsHermitian) :
    ∃ G, InnerInverse H G ∧ Admits k Γ a a G := by
  let z : A → ℂ := fun i => hh.eigenvalues i
  let U := hh.eigenvectorUnitary
  have he : H = diagIn U z := hh.spectral_theorem
  have ho : Over k (diagIn U (invMonoidWithZeroHom ∘ z)) :=
    (h.over hg).spectral hh (fun x => x⁻¹) (fun i => k.inv_mem ((h.over hg).eigenvalues hh i))
  refine ⟨_, ?_, h.power ?_ ho⟩
  · rw [he]
    exact InnerInverse.diagIn U z
  · rw [he]
    exact PowerPoint.diagIn_map invMonoidWithZeroHom U z

theorem Admits.inner_inverse [IsAlgClosed k] [ConjField k] {M : Matrix A B ℂ}
    (h : Admits k Γ a b M) (hg : Γ.over k) (ha : Alphabet k Γ a) (hb : Alphabet k Γ b) :
    ∃ J, InnerInverse M J ∧ Admits k Γ b a J := by
  have e := h.adjoint ha hb
  obtain ⟨G,he,g⟩ := (e.mul h).inner_hermitian hg (isHermitian_conjTranspose_mul_self _)
  exact ⟨_,he.of_gram,g.mul e⟩

end Holant
