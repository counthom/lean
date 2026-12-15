import Holant.ChartReturn

/-!
# Equality of the central summands at every word at once

The summands need only add to their word's marginal support. There
may be no summands at a word.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant
open Classical Replica

variable {A B I U : Type} [Fintype A] [Fintype B] [Fintype U]
  {E : Matrix A U ℂ} {M : Sq U}

omit [Fintype A] in
theorem extend_herm (E : Matrix A U ℂ) (h : M.IsHermitian) : (extendBy E M).IsHermitian := by
  rw [IsHermitian,extendBy,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    h.eq,Matrix.mul_assoc]

theorem Frame.restrict_extend (e : Frame E) (M : Sq U) :
    restrictGate E (extendBy E M) = M := by
  simp only [restrictGate,extendBy,Matrix.mul_assoc,← Matrix.mul_assoc Eᴴ E,e.eq,
    Matrix.one_mul,Matrix.mul_one]

structure Pieces (P : I → Sq A) : Prop where
  proj : ∀ i, OrthProj (P i)
  ne : ∀ i, P i ≠ 0
  off : ∀ i j, i ≠ j → P i * P j = 0

namespace TransferChart
variable {R : Sq (A × B)} (d : TransferChart R)

theorem pieces : Pieces d.sector where
  proj i := ⟨extend_herm _ (d.atoms.e_herm i),by
    rw [sector,d.left.extend_mul,(d.atoms.e_proj i).idem]⟩
  ne i h := d.atoms.e_ne i (by
    have hh := d.left.restrict_extend (d.atoms.e i)
    rw [show extendBy d.E (d.atoms.e i) = 0 from h] at hh
    simpa [restrictGate] using hh.symm)
  off i j h := by
    rw [sector,sector,d.left.extend_mul,d.atoms.e_mul,ite_eq_right h]
    simp [extendBy]

theorem range : ∑ i, d.sector i = d.E * d.Eᴴ := by
  unfold sector extendBy SectorAtoms.e
  simp only [← Matrix.sum_mul,← Matrix.mul_sum,d.atoms.total,Matrix.mul_one]

theorem agreement_eq :
    agreement d.sector = extendBy (d.E ⊗ₖ d.E) (agreement d.atoms.e) := by
  simp only [agreement,sector,extendBy,conjTranspose_kronecker,Matrix.mul_sum,
    Matrix.sum_mul,← mul_kronecker_mul]

theorem support : SupportProjection (realigned d.peak) (agreement d.sector) := by
  rw [peak,extend_realigned,d.agreement_eq]
  exact d.bases.realigned_support.extend (d.left.kron d.left)

theorem herm : (realigned d.peak).IsHermitian := by
  rw [peak,extend_realigned]
  exact extend_herm _ d.bases.realigned_top_herm

variable [DecidableEq A] [DecidableEq B] {Z : Type} [Fintype Z] {k : Subfield ℂ} {Γ : Menu}
  {a : Bundle A} {b : Bundle B} {z : Bundle Z} {R : Z → Sq (A × B)}
  (c : ∀ t, TransferChart (R t))

theorem agreement_cone (s : StableCones k Γ) (e : CopyCone k Γ z)
    (h : SliceMap k Γ z (a ⊙ₕ b) (a ⊙ₕ b) R) :
    SliceMap k Γ z (a.dual ⊙ₕ a.dual) (a.dual ⊙ₕ a.dual)
      (fun t => agreement (c t).sector) :=
  ((peak_cone c e (return_cone c s e h)).realign).support e
    (fun t => (c t).herm) (fun t => (c t).support)

end TransferChart
end Holant
