import Holant.PairImages

/-! # Restriction and extension of a single summand -/

open Matrix
open scoped Kronecker
noncomputable section
namespace Holant
open Classical

variable {A B U V : Type} [Fintype A] [Fintype B] [Fintype U] [Fintype V]
  {E : Matrix A U ℂ} {T : Matrix B V ℂ} {H : Sq (U × V)}

omit [Fintype B] in
theorem Frame.down {L : Matrix A B ℂ} (e : Frame L) (g : E * Eᴴ * L = L) :
    Frame (Eᴴ * L) := by
  unfold Frame
  rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,← Matrix.mul_assoc E Eᴴ,
    g,e.eq]

namespace PairData
variable (d : PairData A B) (e : Frame (Eᴴ * d.L)) (f : Frame (Tᴴ * d.R))

def down (e : Frame (Eᴴ * d.L)) (f : Frame (Tᴴ * d.R)) : PairData U V :=
  { d with L := Eᴴ * d.L, R := Tᴴ * d.R, left_frame := e, right_frame := f }

theorem down_mat : (d.down e f).mat = (E ⊗ₖ T)ᴴ * d.mat := by
  rw [mat,mat,conjTranspose_kronecker,← Matrix.mul_assoc,← mul_kronecker_mul]
  rfl

theorem down_gate : (d.down e f).gate = restrictGate (E ⊗ₖ T) d.gate := by
  rw [gate,gate,d.down_mat]
  exact (restrict_gram _ _).symm

end PairData

theorem SingleBlock.restrict (e : Frame E) (f : Frame T)
    (h : SingleBlock (extendBy (E ⊗ₖ T) H)) : SingleBlock H := by
  obtain ⟨d,w,s⟩ := h
  have g : E * Eᴴ * d.L = d.L := by
    apply d.fixes_left
    rw [← w,extendBy,← Matrix.mul_assoc,← Matrix.mul_assoc,← mul_kronecker_mul,
      e.left,Matrix.one_mul]
  have k : T * Tᴴ * d.R = d.R := by
    apply d.fixes_right
    rw [← w,extendBy,← Matrix.mul_assoc,← Matrix.mul_assoc,← mul_kronecker_mul,
      f.left,Matrix.one_mul]
  refine ⟨d.down (d.left_frame.down g) (d.right_frame.down k),?_,s⟩
  rw [PairData.down_gate,← w,(e.kron f).restrict_extend]

theorem SingleBlock.lift (e : Frame E) (f : Frame T) (h : SingleBlock H) :
    SingleBlock (extendBy (E ⊗ₖ T) H) := by
  obtain ⟨d,rfl,s⟩ := h
  refine ⟨d.push e f,?_,s⟩
  rw [PairData.gate,PairData.gate,PairData.push_mat]
  let W := E ⊗ₖ T
  change extendBy W (d.mat*d.matᴴ) = (W*d.mat)*(W*d.mat)ᴴ
  simp only [extendBy,conjTranspose_mul,Matrix.mul_assoc]

end Holant
