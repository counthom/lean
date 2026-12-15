import Holant.MeasurementBilinearClosure
import Holant.MeasurementSecondBasis
import Holant.MeasurementMatrixAlgebra

/-!
# Simultaneous second basis lemma by trace duality

The paired gates on the second factors are indexed by finite abelian
projective groups. The proof uses only a nondegenerate bilinear trace form.
No change of frame or Hermitian adjoint on these factors is required.
-/

namespace Holant.Measurement.Corners
open Matrix Classical
noncomputable section

variable {W B I : Type} {D T : B → Type}
  [Fintype W] [∀ b, Fintype (D b)] [∀ b, DecidableEq (D b)] [∀ b, Nonempty (D b)]
  [∀ b, Fintype (T b)] [∀ b, DecidableEq (T b)]
  (S : Corners W (fun b => D b × T b))
  {P : ∀ b, I → Super (T b) (T b)}
  {k : Subfield ℂ} {Γ : Menu} {a : Bundle I} {w : Bundle W} {r : Bundle B}

theorem secondPair_dual (b : B) (P : Super (T b) (T b)) :
    bend (reversePair ((S.secondPair b).repr (realigned P))) =
      (S.secondCode b).repr (traceDual (shuffle P)) := by
  rw [secondPair_repr, S.reverse_into, S.bend_into, reverse_lifted, bend_lifted,
    traceDual_bend, secondCode_repr]

theorem display_duals
    (h : SectorDisplay k Γ r a (w ⊙ₕ w) S.secondPair (fun b i => realigned (P b i))) :
    SectorDisplay k Γ r a (ends w) S.secondCode (fun b i => shuffle (P b i)) ∧
    SectorDisplay k Γ r a (ends w) S.secondCode (fun b i => traceDual (shuffle (P b i))) := by
  have hf := Exposed.bend h
  have hg := Exposed.bend (Exposed.reversePair h)
  simp only [S.secondPair_bend] at hf
  simp only [S.secondPair_dual] at hg
  exact ⟨hf, hg⟩

variable [DecidableEq W] [Fintype B] [DecidableEq B] [Nonempty B] [∀ b, Nonempty (T b)]
  [Fintype I] [DecidableEq I] [IsAlgClosed k] [ConjField k]
  {C : ∀ b, Subalgebra ℂ (Super (T b) (T b))} {M : ∀ b, I → Super (T b) (T b)}

theorem bilinear_basis (hm : SectorDisplay k Γ r a (ends w) S.secondCode M)
    (ht : Exposed k Γ r w (fun b => S.into b 1)) (hx : Exposed k Γ r (w ⊙ₕ w) S.partialSwap)
    (hr : Copies k Γ r) (ha : Copies k Γ a) (hq : NoQ k Γ) (hs : ∀ b, Spans (M b) (C b))
    (hc : ∀ b, TraceClosure (C b)) :
    ∃ (Δ : Menu) (H : B → Type) (_ : ∀ b, Group (H b)) (_ : ∀ b, Fintype (H b))
      (Q : ∀ b, RaySystem (H b) (T b)) (J : Type) (_ : Fintype J) (_ : DecidableEq J)
      (q : Bundle J) (Y : J → Sq (W × W)),
      Extends k Γ Δ ∧ (∀ b, ∀ g h : H b, g * h = h * g) ∧ Copies k Δ q ∧
      Exposed k Δ q (w ⊙ₕ w) Y ∧
      ∀ b, Presents (fun i => S.matchPair b * Y i) (S.rightPair Q b) := by
  let d : ∀ b, MatrixSystem (C b) := fun b => (hc b).faithful.system.some
  obtain ⟨Δ, q, e, hq', hp⟩ := S.secondFamily.display_central d hm
    (S.display_second_identity ht hr) hr ha hq hs
  have hf := S.display_pairs hp (hx.keep e) (hr.keep e) hq'
  obtain ⟨hl, hm'⟩ := S.display_duals hf
  choose H j g Q hu hu' using fun b => (hc b).basis (d b)
    (TraceFamily.padded_presents d b) (hl.pin (hr.keep e) b) (hm'.pin (hr.keep e) b)
    ((hm.keep e).pin (hr.keep e) b) (hs b) hq' (ha.keep e) (hq.later e.reach)
    (fun _ hz => ConjField.closed hz)
  obtain ⟨Λ, t, hd⟩ := S.second_dimension (ht.keep e) (hx.keep e) (hr.keep e)
  have hy := S.scale_pairs (hf.keep t) hd (hr.keep (e.trans t)) (hq'.keep t)
  exact ⟨Λ, H, j, g, Q, _, inferInstance, inferInstance, _, _, e.trans t, hu,
    (hr.keep (e.trans t)).product (hq'.keep t), hy, S.right_presentation Q hu'⟩

end
end Holant.Measurement.Corners
