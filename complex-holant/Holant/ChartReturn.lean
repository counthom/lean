import Holant.TransferChart

/-!
# The return operator of a labelled family

The diagram is on the original boundary even when its formula uses
different coordinates and dimensions for each word.
-/

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Holant
open Classical Replica

variable {A B U V : Type} [Fintype A] [Fintype B] [Fintype U] [Fintype V]

theorem extend_product {E : Matrix A U ℂ} {D : Matrix B V ℂ} (e : Frame E) (d : Frame D)
    (X : Sq V) (M : Matrix V U ℂ) (Y : Sq U) :
    extendBy D X * (D * M * Eᴴ) * extendBy E Y = D * (X * M * Y) * Eᴴ := by
  simp only [extendBy,Matrix.mul_assoc,← Matrix.mul_assoc Dᴴ D,← Matrix.mul_assoc Eᴴ E,
    d.eq,e.eq,Matrix.one_mul]

omit [Fintype A] in
theorem extend_gram {E : Matrix A U ℂ} {D : Matrix B V ℂ} (d : Frame D)
    (M : Matrix V U ℂ) :
    (D * M * Eᴴ)ᴴ * (D * M * Eᴴ) = extendBy E (Mᴴ * M) := by
  simp only [extendBy,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
    ← Matrix.mul_assoc Dᴴ D,d.eq,Matrix.one_mul]

omit [Fintype A] in
theorem sandwich_extend (E : Matrix A U ℂ) (M : Sq U) :
    sandwich (extendBy E M) = extendBy (sandwich E) (sandwich M) := by
  rw [extendBy,sandwich_mul,sandwich_mul,extendBy,sandwich_adj]

namespace TransferChart
variable {R : Sq (A × B)} (d : TransferChart R)

def H := extendBy (sandwich d.E) (gramOp (normalized d.F))

def atoms : SectorAtoms (normalized d.F) (CFC.sqrt (marginalA d.F))
    (CFC.sqrt (marginalB d.F)) :=
  Classical.choice (normalized_balanced d.posA d.posB).group_atoms

def bases : Coordinates d.atoms := Classical.choice d.atoms.coordinates

def peak := extendBy (sandwich d.E) d.bases.top
def sector (x : d.atoms.X) := extendBy d.E (d.atoms.e x)

theorem normalized_eqn :
    sandwich (extendBy d.D (quarter (marginalB d.F))⁻¹) * transfer R *
    sandwich (extendBy d.E (quarter (marginalA d.F))⁻¹) =
      sandwich d.D * kraus (normalized d.F) * (sandwich d.E)ᴴ := by
  rw [sandwich_extend,sandwich_extend,d.equation,
    extend_product d.left.sandwich_frame d.right.sandwich_frame,normalized_eq]

theorem gram :
    (sandwich d.D * kraus (normalized d.F) * (sandwich d.E)ᴴ)ᴴ *
    (sandwich d.D * kraus (normalized d.F) * (sandwich d.E)ᴴ) = d.H :=
  extend_gram d.right.sandwich_frame _

variable {Z : Type} [Fintype Z] {k : Subfield ℂ} {Γ : Menu}
  {a : Bundle A} {b : Bundle B} {z : Bundle Z} {R : Z → Sq (A × B)}
  (c : ∀ t, TransferChart (R t))

theorem return_cone [DecidableEq A] [DecidableEq B] (s : StableCones k Γ)
    (e : CopyCone k Γ z) (h : SliceMap k Γ z (a ⊙ₕ b) (a ⊙ₕ b) R) :
    SliceMap k Γ z (ends a.dual) (ends a.dual) (fun t => (c t).H) := by
  have ha := (h.transfer.adjoint e s).act_one
  have hb := h.transfer.act_one
  simp_rw [fun t => (c t).first] at ha
  simp_rw [fun t => (c t).second] at hb
  have u := ha.inverse_quarter e (fun t => (c t).left) (fun t => (c t).posA)
  have v := hb.inverse_quarter e (fun t => (c t).right) (fun t => (c t).posB)
  have w := ((v.sandwich e s).mul h.transfer e).mul (u.sandwich e s) e
  simp_rw [fun t => (c t).normalized_eqn] at w
  have g := (w.adjoint e s).mul w e
  simp_rw [fun t => (c t).gram] at g
  exact g

theorem peak_cone [DecidableEq A] (e : CopyCone k Γ z)
    (h : SliceMap k Γ z (ends a) (ends a) (fun t => (c t).H)) :
    SliceMap k Γ z (ends a) (ends a) (fun t => (c t).peak) :=
  h.limit e (fun t => (c t).left.sandwich_frame) (fun t => (c t).bases.limit.1)

end TransferChart
end Holant
