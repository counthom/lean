import Holant.MeasurementTraceLabels
import Holant.MeasurementSecond
import Holant.MeasurementReadout

/-!
# Central letters from an exposed spanning family

On each second factor the matrix-space algebra is adjoint closed and
contains the scalar projection centrally. The joint family need only
span this algebra, since separation follows from the trace form.
No normalized family or individual physical selector is required.
-/

namespace Holant.Measurement
open Matrix Classical
open scoped Kronecker ComplexOrder
noncomputable section

variable {A : Type} [Fintype A] [DecidableEq A]

structure ScalarCentral (C : Subalgebra ℂ (Super A A)) : Prop where
  adjoint : ∀ X ∈ C, Xᴴ ∈ C
  scalar_mem : scalarLine A ∈ C
  scalar_commute : ∀ X ∈ C, scalarLine A * X = X * scalarLine A

theorem ScalarCentral.faithful {C : Subalgebra ℂ (Super A A)} (h : ScalarCentral C) :
    TraceFaithful C := by
  intro X hx hh
  apply trace_conjTranspose_mul_self_eq_zero_iff.mp
  rw [trace_mul_comm]
  exact hh _ (h.adjoint X hx)

namespace Corners
variable {W B I : Type} {D T : B → Type}
  [Fintype W] [∀ b, Fintype (D b)] [∀ b, DecidableEq (D b)] [∀ b, Nonempty (D b)]
  [∀ b, Fintype (T b)] [∀ b, DecidableEq (T b)]
  (S : Corners W (fun b => D b × T b))

def secondFamily : TraceFamily (W × W) (fun b => T b × T b) where
  E := S.secondCode
  off := by
    intro b c h X Y
    rw [S.secondCode_repr, S.secondCode_repr, Corners.into_other _ h]

theorem secondCode_one (b : B) :
    (S.secondCode b).repr 1 = S.into b 1 ⊗ₖ (S.into b 1)ᵀ := by
  have he : lifted (D b) (1 : Sq (T b × T b)) = 1 := by
    rw [← one_kronecker_one, lifted_kron, one_kronecker_one, one_kronecker_one]
  rw [secondCode_repr, he]
  simp only [into, matrixSpace, Matrix.mul_one, ← mul_kronecker_mul, transpose_mul]

variable [Fintype B] [DecidableEq B] {k : Subfield ℂ} {Γ : Menu}
  {a : Bundle I} {w : Bundle W} {r : Bundle B}

theorem display_second_identity (ht : Exposed k Γ r w (fun b => S.into b 1))
    (hr : Copies k Γ r) :
    Exposed k Γ r (ends w) (fun b => (S.secondCode b).repr 1) := by
  simp only [S.secondCode_one]
  exact ht.tensor ht.dual_gate hr

variable [DecidableEq W] [Nonempty B] [∀ b, Nonempty (T b)] [Fintype I] [DecidableEq I]
  {C : ∀ b, Subalgebra ℂ (Super (T b) (T b))} {M : ∀ b, I → Super (T b) (T b)}
  [IsAlgClosed k] [ConjField k]

theorem second_projections (hm : SectorDisplay k Γ r a (ends w) S.secondCode M)
    (ht : Exposed k Γ r w (fun b => S.into b 1)) (hr : Copies k Γ r)
    (ha : Copies k Γ a) (hq : NoQ k Γ) (hs : ∀ b, Spans (M b) (C b))
    (hc : ∀ b, ScalarCentral (C b)) :
    ∃ (Δ : Menu) (J : Type) (_ : Fintype J) (_ : DecidableEq J)
      (q : Bundle J) (P : ∀ b, J → Super (T b) (T b)),
      Extends k Γ Δ ∧ Copies k Δ q ∧
      SectorDisplay k Δ r q (ends w) S.secondCode P ∧ ∀ b, BlockLetters (P b) := by
  let d : ∀ b, MatrixSystem (C b) := fun b => (hc b).faithful.system.some
  obtain ⟨Δ, q, e, hq', hp⟩ := S.secondFamily.display_central d hm
    (S.display_second_identity ht hr) hr ha hq hs
  refine ⟨Δ, TraceFamily.Pieces d, inferInstance, inferInstance, q, TraceFamily.padded d,
    e, hq', hp, fun b => ?_⟩
  exact ⟨(d b).X, inferInstance, (d b).central, TraceFamily.padded_presents d b,
    (d b).central_orthogonal (hc b).adjoint, (d b).central_ne, (d b).total,
    (d b).scalarLine_mem (hc b).scalar_mem (hc b).scalar_commute⟩

end Corners
end
end Holant.Measurement
