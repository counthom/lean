import Holant.SeparatedRows

/-!
# Balance survives summing labels that are visible on two slots

The old matrix tests restrict to the sector slots. Mixed terms
disappear already at the level of each one-slot marginal.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Network
open Classical Replica Residual Compression

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k k' : Subfield ℂ} {Γ Δ : Menu} {x y : Data R N}

omit [Fintype X] in
theorem compressed_tests (R : E → Edge) (N : X → Node R) (M : ArrayM) :
    ∃ B, ∀ i t j, restrictGate (target R N i t j)
      (localSum M (site (physicalTypes R) (layout N) i j)) = localSum B (word R N i t j) := by
  obtain ⟨B,h⟩ := assign_test (W := localType R) (fun z =>
    restrictGate ((R z.1).sectors.E z.2) (localSum M (tag (physicalTypes R) z.1)))
  refine ⟨B,fun i t j => ?_⟩
  let e := (N i).edge j
  exact ((R e).sectors.compress_slot M B (a := tag (physicalTypes R) e) (B := small R e)
    (fun s => h ⟨e,s⟩) ((N i).sector t j) ((N i).sign j))

theorem trace_extend {A B : Type} [Fintype A] [Fintype B] (F : Matrix A B ℂ)
    (M : Sq A) (L : Sq B) : (M * extendBy F L).trace = (restrictGate F M * L).trace := by
  rw [extendBy,← Matrix.mul_assoc,trace_mul_comm _ Fᴴ,restrictGate]
  simp only [Matrix.mul_assoc]

theorem Separated.balanced (d : Separated N) (h : BalancedList (catalogue y)) :
    Compression.Balanced (assemble y) := by
  apply balanced_iff.mpr
  intro M
  obtain ⟨B,r⟩ := compressed_tests R N M
  have g := balanced_iff.mp h B
  rw [catalogue,named,total_listed,Fintype.sum_sigma] at g
  rw [catalogue,named,total_listed,Fintype.sum_sigma,← g]
  refine Finset.sum_congr rfl fun i _ => ?_
  let p := panelAt (physicalTypes R) (layout N) i
  change (∑ _ : Unit, moment M (tab p.slots ((assemble y) ⟨i,()⟩))) = _
  rw [Fintype.sum_unique]
  erw [p.moment_eq M ((assemble y) ⟨i,()⟩)]
  change (∑ j, (localSum M (site (physicalTypes R) (layout N) i j) *
    slotGram (tensor (assemble y) i) j).trace) =
    ∑ t : (N i).label.ι, moment B (tab (piece R N i t).slots (y ⟨i,t⟩))
  simp_rw [d.gram,Matrix.mul_sum,trace_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  erw [(piece R N i t).moment_eq B (y ⟨i,t⟩)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [trace_extend,r]
  rfl

end Holant.Layout.Network
