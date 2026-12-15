import Holant.SliceWeight
import Holant.Lift

/-!
# Local coordinates on the two marginal images of a positive gate

The transfer has a conjugated first boundary. No image frame in this
file needs to be a diagram.
-/

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Holant
open Classical

variable {A B I U V : Type} [Fintype A] [Fintype B] [Fintype U] [Fintype V] [Fintype I]

omit [Fintype U] in
theorem Frame.sandwich_frame {E : Matrix A U ℂ} (e : Frame E) :
    Frame (sandwich E) := e.kron e.conjugate

omit [Fintype A] [Fintype B] in
theorem transfer_push (E : Matrix A U ℂ) (D : Matrix B V ℂ) (M : Matrix (U × V) I ℂ) :
    transfer (extendBy (E.map star ⊗ₖ D) (M * Mᴴ)) =
      sandwich D * kraus (slices M) * (sandwich E)ᴴ := by
  let W := E.map star ⊗ₖ D
  have he : extendBy W (M * Mᴴ) = (W * M) * (W * M)ᴴ := by
    simp only [extendBy,conjTranspose_mul,Matrix.mul_assoc]
  rw [he,transfer_gram,sandwich_adj]
  unfold W kraus
  simp only [slices_push,sandwich_mul,Matrix.mul_sum,Matrix.sum_mul]

theorem extend_realigned (E : Matrix A U ℂ) (T : Sq (U × U)) :
    realigned (extendBy (sandwich E) T) = extendBy (E ⊗ₖ E) (realigned T) := by
  simpa only [extendBy,restrictGate,conjTranspose_kronecker,sandwich_adj,
    conjTranspose_conjTranspose] using (restrict_realigned Eᴴ T).symm

variable [DecidableEq A] [DecidableEq B]

structure TransferChart (R : Sq (A × B)) where
  U : Type
  V : Type
  [uf : Fintype U]
  [vf : Fintype V]
  [ud : DecidableEq U]
  [vd : DecidableEq V]
  E : Matrix A U ℂ
  D : Matrix B V ℂ
  F : A × B → Matrix V U ℂ
  left : Frame E
  right : Frame D
  posA : (marginalA F).PosDef
  posB : (marginalB F).PosDef
  equation : transfer R = sandwich D * kraus F * (sandwich E)ᴴ

attribute [instance] TransferChart.uf TransferChart.vf TransferChart.ud TransferChart.vd

namespace TransferChart
variable {R : Sq (A × B)}

theorem exists_chart (h : R.PosSemidef) : Nonempty (TransferChart R) := by
  let M := CFC.sqrt R
  have hr : R = M * Mᴴ := by
    rw [show Mᴴ = M from (CFC.sqrt_nonneg R).posSemidef.isHermitian.eq,← sq]
    exact (CFC.sq_sqrt _ h.nonneg).symm
  obtain ⟨P,_,hp⟩ := support_available (marginalA_psd (slices M))
  obtain ⟨Q,_,hq⟩ := support_available (marginalB_psd (slices M))
  obtain ⟨U,fu,E,he,_,_,rfl⟩ := hp.proj.frame_over (k := ⊤) P (fun _ _ => Subfield.mem_top _)
  obtain ⟨V,fv,D,hd,_,_,rfl⟩ := hq.proj.frame_over (k := ⊤) Q (fun _ _ => Subfield.mem_top _)
  let W := E.map star ⊗ₖ D
  let N := Wᴴ * M
  refine ⟨{
    U := U, V := V, E := E, D := D, F := slices N,
    left := he, right := hd, posA := ?_, posB := ?_, equation := ?_ }⟩
  · rw [show N = (E.map star ⊗ₖ D)ᴴ * M from rfl,cut_marginalA hq]
    exact hp.faithful (marginalA_psd _) he rfl
  · rw [show N = (E.map star ⊗ₖ D)ᴴ * M from rfl,cut_marginalB hp]
    exact hq.faithful (marginalB_psd _) hd rfl
  · have hh : W * N = M := slices_recover hp hq
    have hu : extendBy W (N * Nᴴ) = R := by
      conv_rhs => rw [hr,← hh]
      simp only [extendBy,conjTranspose_mul,Matrix.mul_assoc]
    exact (congrArg transfer hu.symm).trans (transfer_push E D N)

variable (d : TransferChart R)

omit [DecidableEq A] in
theorem first : act (transfer R)ᴴ 1 = extendBy d.E (marginalA d.F) := by
  rw [d.equation,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    act_mul,act_mul,sandwich_adj,act_sandwich,act_sandwich,Matrix.mul_one,
    conjTranspose_conjTranspose,d.right.eq]
  rfl

omit [DecidableEq B] in
theorem second : act (transfer R) 1 = extendBy d.D (marginalB d.F) := by
  rw [d.equation,act_mul,act_mul,sandwich_adj,act_sandwich,act_sandwich,Matrix.mul_one,
    conjTranspose_conjTranspose,d.left.eq]
  rfl

end TransferChart
end Holant
