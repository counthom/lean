import Holant.ChartAgreement
import Holant.SupportedTest

/-!
# The supported obstruction test on one word

Realign after raising the ambient return to a positive power. A single
sector permits compression using only the marginal support itself.
-/

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Holant
open Classical Replica

variable {A B U V : Type} {k k' : Subfield ℂ} {Γ Δ : Menu} {a b : Bundle A}

theorem Replica.ConeMap.realign {M : Sq (A × A)}
    (h : ConeMap k Γ (ends a) (ends a) M) :
    ConeMap k Γ (a ⊙ₕ a) (a ⊙ₕ a) (realigned M) := by
  unfold ConeMap ends at h
  unfold ConeMap
  rw [Bundle.dual_pair,Bundle.dual_dual] at h
  rw [Bundle.dual_pair]
  exact (h.perm (.prod (.refl _) (.comm _ _))).interchange

variable [Fintype A]

def SquareTest (k : Subfield ℂ) (Γ : Menu) (a : Bundle A) : Prop :=
  ∀ {U : Type} [Fintype U] [DecidableEq U] [Nonempty U]
    (E : Matrix A U ℂ) (M : Sq (A × A)) (G : Sq (U × U)), Frame E →
      ConeMap k Γ a a (E * Eᴴ) → ConeMap k Γ (a ⊙ₕ a) (a ⊙ₕ a) M →
      G.PosDef → restrictGate (E ⊗ₖ E) M ^ 2 = G ^ 2 →
      Factors (A := U) (B := U) (R := ℂ) G

theorem NoQ.square_test [DecidableEq A] [IsAlgClosed k] [ConjField k] (hq : NoQ k Γ)
    (hg : Γ.over k)
    (h : ∀ P M, ConeMap k' Δ b b P → ConeMap k' Δ (b ⊙ₕ b) (b ⊙ₕ b) M →
      JointLimit k Γ a P M) : SquareTest k' Δ b := by
  intro U _ _ _ E M G e hp hu hd hs
  have hf : (restrictGate (E ⊗ₖ E) M ^ 2).PosDef :=
    hs.symm ▸ (hd.posSemidef.pow 2).posDef_iff_isUnit.mpr (hd.isUnit.pow 2)
  have he := hq.supported_product hg (h _ _ hp hu) e.eq (by decide : 0 < 2)
    (by simpa only [restrictGate,conjTranspose_kronecker] using hf)
  rw [← conjTranspose_kronecker,← restrictGate,hs] at he
  exact he.power_point (.root hd.posSemidef (by decide))

theorem Frame.restrict_product [Fintype U] (J : Matrix U V ℂ) {E : Matrix A U ℂ}
    (e : Frame E) (M : Sq U) :
    restrictGate (E * J) (extendBy E M) = restrictGate J M := by
  simp only [restrictGate,extendBy,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Eᴴ E,
    e.eq,Matrix.one_mul]

namespace TransferChart
variable [Fintype B] {R : Sq (A × B)} (d : TransferChart R)

theorem one_image (h : Subsingleton d.atoms.X) (x : d.atoms.X) :
    (d.E * d.bases.J x) * (d.E * d.bases.J x)ᴴ = d.E * d.Eᴴ := by
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (d.bases.J x),
    d.bases.rangeJ,← Matrix.mul_assoc]
  change d.sector x = _
  rw [← d.range,Fintype.sum_eq_single x]
  exact fun y hy => (hy (h.elim y x)).elim

theorem realigned_power [DecidableEq A] (x : d.atoms.X) (n : ℕ) :
    let E := d.E * d.bases.J x
    restrictGate (E ⊗ₖ E) (realigned (d.H ^ (n + 1))) ^ 2 =
      exchanged (d.atoms.S x) (d.bases.localOp x ^ (n + 1)) ^ 2 := by
  dsimp only
  rw [H,d.left.sandwich_frame.extend_pow,extend_realigned,mul_kronecker_mul,
    (d.left.kron d.left).restrict_product]
  exact d.bases.same_square x _

theorem local_line [DecidableEq A] (test : SquareTest k Γ a)
    (p : ConeMap k Γ a a (d.E * d.Eᴴ)) (g : ConeMap k Γ (ends a) (ends a) d.H)
    (h : Subsingleton d.atoms.X) (x : d.atoms.X) :
    d.bases.localOp x = line (d.bases.D x) ((d.bases.z x)⁻¹ • d.bases.D x) := by
  have : Nonempty (d.atoms.S x) := ⟨d.atoms.s₀ x⟩
  let c := d.bases
  by_contra hn
  obtain ⟨n,hpos,hd,hf⟩ := finite_witness (d.atoms.s₀ x) (c.local_herm x) (c.local_star x)
    (c.D_pos x) ((c.D_pos x).smul (inv_pos.mpr (c.z_pos x))) (c.local_limit x) hn
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  exact hf (test _ _ _ (d.left.comp (c.frameJ x)) (by rwa [d.one_image h x])
    (g.pow n).realign hd (d.realigned_power x n))

end TransferChart
end Holant
