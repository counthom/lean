import Holant.ExposeData

/-!
# Recovering the original value by summing the new labels

The sum is over local labels chosen independently. The graph itself
annihilates a mismatch between the two sectors on the same edge.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Network
open Classical Replica Residual Compression Measurement

variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {G : X → Ports E}
    {k : Subfield ℂ} {Γ Δ : Menu} {x : State (physicalTypes R) G}

theorem collapse_value {N : X → Node R} (z : Data R N) :
    closedValue (collapse z) = ∑ t : Choice N, Network.value z t := by
  rw [closedValue,collapse,tensor_pack,contraction]
  unfold Network.value contraction
  rw [Finset.sum_comm (s := Finset.univ (α := Choice N))]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Finset.sum_apply]
  exact Fintype.prod_sum (fun i t => original R N z i t (fun j => a ((N i).edge j)))

namespace LabelsFor
variable (d : LabelsFor k Γ R G)

theorem restore (x : State (physicalTypes R) G) : collapse (d.expose x) = x := by
  apply state_ext
  intro i
  rw [collapse,tensor_pack]
  simp_rw [d.original_eq,← sum_mulVec]
  let M := mask R G i
  have e : (∑ t : (d.node i).label.ι, across (fun j => M j ((d.node i).sector t j))) =
      (1 : Sq (∀ j, rowSpace (physicalTypes R) G i j)) := by
    rw [← (d.p i).place.sum_comp]
    simp only [Equiv.symm_apply_apply]
    have b : (∑ t : ∀ j, (R ((G i).edge j)).sectors.I, across (fun j => M j (t j))) = across (fun j => ∑ s, M j s) :=
      Closing.across_sum M
    have a (j) : (∑ s, M j s) = 1 := mask_total _ _
    rw [b]
    simp_rw [a]
    exact across_one
  rw [e,one_mulVec]

theorem total (x : State (physicalTypes R) G) :
    (∑ t : Choice d.node, Network.value (d.expose x) t) = closedValue x := by
  rw [← collapse_value,d.restore]

theorem returns (h : FullCuts x) : FullCuts (d.expose x) := by
  apply full_after_sum
  rw [d.restore]
  exact h

theorem family (h : Available k Γ x) (c : Compression.Closed G)
    (r : ∀ e, ResidualData k Γ (R e).port.wire (R e).sectors) :
    Family k Γ R d.node (d.expose x) :=
  ⟨r,d.alphabet,d.joint_exposed h,c.injective⟩

end LabelsFor
end Holant.Layout.Network
