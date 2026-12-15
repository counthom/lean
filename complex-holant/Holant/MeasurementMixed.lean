import Holant.MeasurementCross
import Holant.MeasurementLabels

/-!
# Exact alphabets and the mixed orientation

Reverse the realignment of an exposed paired letter and divide by the
dimension. The resulting gate is the projection onto that ray for the
trace pairing. Its agreement gives exact group labels, even if the input
alphabet has zeros and repetitions.
-/

namespace Holant.Measurement
open Matrix
open scoped Kronecker
noncomputable section

variable {I G D : Type} {k : Subfield ℂ} {Γ : Menu}
variable {a : Bundle I} {b : Bundle D}

def uncouple (M : Sq (D × D)) : Super D D :=
  of fun x y => M (x.1, y.2) (x.2, y.1)

theorem Exposed.uncouple {F : I → Sq (D × D)} (h : Exposed k Γ a (b ⊙ₕ b) F) :
    Exposed k Γ a (ends b) (fun i => uncouple (F i)) := by
  unfold Exposed ends at h ⊢
  rw [Bundle.dual_pair] at h
  rw [Bundle.dual_pair, Bundle.dual_dual]
  let e := (Bundle.Perm.assoc b b.dual (b ⊙ₕ b.dual)).trans
    ((Bundle.Perm.prod (.refl b) (((Bundle.Perm.assoc b.dual b b.dual).symm.trans
      (.prod (.comm b.dual b) (.refl b.dual))).trans (.assoc b b.dual b.dual))).trans
      (.symm (.assoc b b (b.dual ⊙ₕ b.dual))))
  exact Draw.perm (.prod (.refl _) (.prod (.refl _) (.comm _ _)))
    (Draw.perm (.prod (.refl _) e.symm) h)

variable [Fintype D]

theorem act_bilinear (M N : Sq D) (X : Sq D) :
    act (uncouple (M ⊗ₖ N)) X = (N * X).trace • M := by
  rw [trace_mul_comm]
  ext i j
  simp only [act, square, mulVec, dotProduct, flat, Fintype.sum_prod_type, uncouple,
    of_apply, kroneckerMap_apply, trace, diag_apply, mul_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  ring

variable [DecidableEq D]

theorem act_uncouple (U : RayMatrix D) (X : Sq D) :
    act (uncouple (gateOf U)) X = ((U⁻¹).val * X).trace • U.val :=
  act_bilinear _ _ _

namespace RaySystem
variable [CommGroup G] [Fintype G] (P : RaySystem G D)

def mixedGate (g : G) : Super D D :=
  (Fintype.card D : ℂ)⁻¹ • uncouple (gateOf (P.U g))

theorem mixedGate_act (g : G) (X : Sq D) : act (P.mixedGate g) X = P.mixed g X := by
  rw [mixedGate, ← asEnd_apply, asEnd_smul, asEnd_apply, act_uncouple, smul_smul]
  change _ = ((((P.U g)⁻¹).val * X).trace / Fintype.card D) • (P.U g).val
  rw [div_eq_inv_mul]

variable [Nonempty D]

theorem mixedGate_trace (g : G) : (P.mixedGate g).trace = 1 := by
  have hd : (Fintype.card D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mixedGate, trace_smul]
  change (Fintype.card D : ℂ)⁻¹ * crossed (gateOf (P.U g)) = _
  rw [crossed_gate, inv_mul_cancel₀ hd]

theorem mixed_resolution : Resolution P.mixedGate := by
  have hi (g : G) : IsIdempotentElem (P.mixedGate g) := by
    apply super_ext
    intro X
    rw [act_mul, P.mixedGate_act, P.mixedGate_act]
    exact LinearMap.congr_fun (P.mixed_idempotent g).eq X
  refine ⟨hi, ?_, ?_, fun g => rank_one_of_idempotent (hi g) (P.mixedGate_trace g)⟩
  · intro g h hn
    apply super_ext
    intro X
    rw [act_mul, P.mixedGate_act, P.mixedGate_act]
    have hz : act (0 : Super D D) X = 0 := by apply flat_injective; simp
    rw [hz]
    exact LinearMap.congr_fun (P.mixed_disjoint hn) X
  · apply super_ext
    intro X
    rw [sum_act, act_one]
    simp_rw [P.mixedGate_act]
    rw [← LinearMap.sum_apply, P.mixed_complete, Module.End.one_apply]

theorem mixed_labels [Fintype I] [DecidableEq I] {F : I → Sq (D × D)}
    (h : Exposed k Γ a (b ⊙ₕ b) F) (hc : Copies k Γ a)
    (ha : ∀ i, F i = 0 ∨ ∃ g, F i = gateOf (P.U g))
    (hr : ∀ g, ∃ i, F i = gateOf (P.U g)) :
    ∃ (Δ : Menu) (n : ℕ), Extends k Γ Δ ∧ Labels k Δ n (ends b) P.mixedGate := by
  apply P.mixed_resolution.labels (h.uncouple.scale (k.inv_mem (natCast_mem k (Fintype.card D)))) hc
  · intro i
    rcases ha i with hz|⟨g, hg⟩
    · left
      rw [hz]
      exact smul_zero _
    · exact Or.inr ⟨g, by rw [hg, mixedGate]⟩
  · intro g
    obtain ⟨i, hi⟩ := hr g
    exact ⟨i, by rw [hi, mixedGate]⟩

theorem paired_of_labels {n : ℕ} (h : Labels k Γ n (ends b) P.mixedGate) :
    Exposed k Γ (label G n) (b ⊙ₕ b) (fun g => gateOf (P.U g)) := by
  have he : Exposed k Γ (label G n) (ends b) P.mixedGate := h.controlDraw true
  apply Draw.without_change (he.paired_order.scale (natCast_mem k (Fintype.card D)))
  rintro ⟨g, ⟨i,j⟩, ⟨r,s⟩⟩
  have hd : (Fintype.card D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact mul_inv_cancel_left₀ hd _

end RaySystem
end
end Holant.Measurement
