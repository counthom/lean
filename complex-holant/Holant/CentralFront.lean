import Holant.PairRestrict
import Holant.CodeFamily

/-!
# Central pieces on the physical first slot

The transfer uses the dual slot. Transposing every central projection
recovers a resolution of the support of the ordinary partial trace.
-/

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Holant
open Classical Replica Residual

variable {A B I U : Type} [Fintype A] [Fintype B] [Fintype U]
  {E : Matrix A U ℂ} {M : Sq U} {P : I → Sq A}

theorem Pieces.transpose (p : Pieces P) : Pieces (fun i => (P i)ᵀ) where
  proj i := (p.proj i).transpose
  ne i e := p.ne i (by simpa using congrArg Matrix.transpose e)
  off i j h := by rw [← Matrix.transpose_mul,p.off j i (Ne.symm h),transpose_zero]

omit [Fintype A] in
theorem extend_transpose (E : Matrix A U ℂ) (M : Sq U) :
    (extendBy E M)ᵀ = extendBy (E.map star) Mᵀ := by
  rw [extendBy,transpose_mul,transpose_mul,← Matrix.mul_assoc,extendBy]
  have h : (E.map star)ᴴ = Eᵀ := by ext; simp
  rw [h]
  rfl

theorem Frame.extend_support [DecidableEq U] (e : Frame E) (p : M.PosDef) :
    SupportProjection (extendBy E M) (E * Eᴴ) := by
  have g : SupportProjection M 1 :=
    ⟨isHermitian_one,Matrix.one_mul _,Matrix.one_mul _,M⁻¹,pd_mul_inv p⟩
  have h := g.extend e
  simpa only [extendBy,Matrix.mul_one] using h

namespace TransferChart
variable {R : Sq (A × B)} (d : TransferChart R)

def central (x : d.atoms.X) := (d.sector x)ᵀ

theorem central_pieces : Pieces d.central := d.pieces.transpose

theorem central_sum : ∑ i, d.central i = (d.E * d.Eᴴ)ᵀ := by
  rw [← d.range,transpose_sum]
  rfl

omit [Fintype A] in
theorem partial_transfer [DecidableEq B] (h : R.IsHermitian) :
    partialLeft R = (Holant.act (transfer R)ᴴ 1)ᵀ := by
  ext i j
  simp [partialLeft,Holant.act,square,flat,mulVec,dotProduct,Fintype.sum_prod_type,one_apply,
    transfer,h.apply]

theorem central_support (h : R.IsHermitian) :
    SupportProjection (partialLeft R) (∑ i, d.central i) := by
  rw [partial_transfer h,d.first,extend_transpose,d.central_sum,transpose_mul]
  have hm : (d.E.map star)ᴴ = d.Eᵀ := by ext; simp
  have g := d.left.conjugate.extend_support d.posA.transpose
  rw [hm] at g
  exact g

variable [DecidableEq A] [DecidableEq B] {Γ : Menu} {k : Subfield ℂ}
  {a : Bundle A} {b : Bundle B} {Z : Type} [Fintype Z] {z : Bundle Z}
  {R : Z → Sq (A × B)} (c : ∀ t, TransferChart (R t))

theorem central_cone (s : StableCones k Γ) (e : CopyCone k Γ z)
    (h : SliceMap k Γ z (a ⊙ₕ b) (a ⊙ₕ b) R) :
    SliceMap k Γ z (a ⊙ₕ a) (a ⊙ₕ a) (fun t => agreement (c t).central) := by
  have g := (agreement_cone c s e h).transpose
  rw [Bundle.dual_pair,Bundle.dual_dual] at g
  simp only [agreement,transpose_sum,← kroneckerMap_transpose] at g
  exact g

end TransferChart
end Holant
