import Holant.MeasurementTraceProduct
import Holant.MeasurementCentral

/-!
# Spanning a disjoint product on the physical image

The sector label and the original family label span the product of the
sector algebras. The same displayed matrices give separating testers, so
the trace projection and sector rules apply to this product.
-/

namespace Holant.Measurement
open Matrix Classical
noncomputable section

variable {W B I : Type} {D : B → Type}
  [Fintype W] [DecidableEq W] [Fintype B] [∀ b, Fintype (D b)] [∀ b, DecidableEq (D b)]
  {k : Subfield ℂ} {Γ : Menu} {a : Bundle I} {w : Bundle W} {r : Bundle B}

namespace TraceFamily
variable (F : TraceFamily W D) (h : F.support = 1)
  {C : ∀ b, Subalgebra ℂ (Sq (D b))} (d : ∀ b, MatrixSystem (C b))

theorem mem_whole (b : B) {X : Sq (D b)} (hx : X ∈ C b) :
    (F.E b).repr X ∈ (F.whole h d).range := by
  let L : ∀ b, ∀ j, Sq ((d b).D j) := Pi.single b ((d b).alg ⟨X, hx⟩)
  let Y : ∀ p : Pieces d, Sq (Piece d p) := fun p => L p.1 p.2
  have he : components d Y = Pi.single b X := by
    funext c
    change (d c).into (L c) = _
    by_cases hc : c = b
    · subst c
      dsimp only [L]
      rw [Pi.single_eq_same, Pi.single_eq_same]
      change ((d b).alg.symm ((d b).alg _)).val = _
      rw [AlgEquiv.symm_apply_apply]
    · dsimp only [L]
      rw [Pi.single_eq_of_ne hc, Pi.single_eq_of_ne hc, map_zero]
  refine ⟨Y, ?_⟩
  change F.assemble h (components d Y) = _
  rw [he, F.assemble_single]

variable [Fintype I] {M : ∀ b, I → Sq (D b)}

theorem spans_whole (hs : ∀ b, Spans (M b) (C b)) :
    Spans (fun z : B × I => (F.E z.1).repr (M z.1 z.2)) (F.whole h d).range := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨b, i⟩, rfl⟩
    exact F.mem_whole h d b ((hs b).mem i)
  · rintro _ ⟨Y, rfl⟩
    change F.whole h d Y ∈ _
    rw [F.whole_apply]
    apply Submodule.sum_mem
    intro b _
    let L := (d b).alg.symm (fun j => Y ⟨b, j⟩)
    obtain ⟨u, hu⟩ := (hs b).rep L.property
    change (F.E b).repr L.val ∈ _
    rw [← hu, blend, map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(b, i), rfl⟩)

end TraceFamily

variable [Fintype I] [DecidableEq I] {S : Subalgebra ℂ (Sq W)} {L : I → Sq W}

theorem Exposed.separates (h : Exposed k Γ a w L) (ha : Copies k Γ a) (hs : Spans L S)
    (ht : TraceFaithful S) : Separates S {T | Has k Γ w T} := by
  intro X hx hh
  apply ht.separates X hx
  intro Y hy
  obtain ⟨u, rfl⟩ := hs.rep hy
  rw [blend, Matrix.sum_mul, trace_sum]
  exact Finset.sum_eq_zero fun i _ => by
    rw [Matrix.smul_mul, trace_smul, hh _ (h.pin ha i), smul_zero]

theorem Exposed.system_labels [IsAlgClosed k] [ConjField k] (h : Exposed k Γ a w L)
    (ha : Copies k Γ a) (hq : NoQ k Γ) (hs : Spans L S) (d : MatrixSystem S) :
    ∃ (Δ : Menu) (n : ℕ) (_ : Nonempty d.X), Extends k Γ Δ ∧ Labels k Δ n w d.central := by
  obtain ⟨_, P, hp, he⟩ := h.trace_projection ha.over ha.alphabet hq hs
    (h.separates ha hs d.trace_faithful)
  obtain ⟨Δ, n, f, t, _, hl⟩ := d.controls ha.over hp he
  exact ⟨Δ, n, f, t, hl⟩

end
end Holant.Measurement
