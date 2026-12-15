import Holant.StrandPhysical

/-!
# Expanding a vertex by all its local words

Fullness uses the independent sector coordinates.
The actual value uses the sum of the converters, with no free label.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Strand
open Classical Replica Residual Reversed Tower Network

variable {E X : Type} {W : E → Port}
open Compression

variable (d : ∀ e, System (W e)) (G : X → Ports E)

variable {k : Subfield ℂ} {Γ : Menu} {p : Port}

theorem across_sums {I : Type} [Fintype I] [DecidableEq I] {U D S : I → Type}
    [∀ i, Fintype (S i)] (M : ∀ i, S i → Matrix (U i) (D i) ℂ) :
    (∑ t : ∀ i, S i, across (fun i => M i (t i))) = across (fun i => ∑ s, M i s) := by
  ext a b
  simp only [Matrix.sum_apply,across,of_apply]
  exact (Fintype.prod_sum (fun i s => M i s (a i) (b i))).symm

variable [Fintype E] [Fintype X]

variable (a : LabelsFor k Γ (old d) G) (x : State W G)

abbrev atSlot (i : X) (j : (G i).I) :=
  (d ((G i).edge j)).component ((G i).sign j)

theorem one_word (i : X) (t : (a.node i).label.ι) :
    original (pieces d) (split d a.node) (ungroup d a.node (a.expose x)) i t =
    (across (fun j => atSlot d G i j ((a.node i).sector t j)) *ᵥ tensor x i) ∘
      collect (fibers d G i) := by
  let M := fun (j : (G i).I) (b : (d ((G i).edge j)).K) =>
    source (pieces d) (split d a.node) i t ⟨j,b⟩
  let v := across (a.readAt i t) *ᵥ tensor x i
  have h := group_action (U := fibers d G i) (V := spaces d a.node i t)
    M (v ∘ joinSlots d a.node i t)
  change across (fun j => across (M j)) *ᵥ v = _ at h
  dsimp only [v] at h
  rw [mulVec_mulVec,across_mul] at h
  rw [original,ungroup_row,a.exposed_row]
  funext z
  exact congrFun h.symm (collect (fibers d G i) z)

theorem expand_eq :
    collapse (ungroup d a.node (a.expose x)) = expand d G x := by
  apply state_ext
  intro i
  rw [collapse,tensor_pack,expand,flatten,tensor_pack,tensor_push]
  rw [← (a.p i).place.sum_comp]
  simp_rw [one_word]
  funext z
  simp only [Finset.sum_apply,Function.comp_apply,Equiv.symm_apply_apply]
  have h := congrArg (fun M => (M *ᵥ tensor x i) (collect (fibers d G i) z))
    (across_sums (atSlot d G i))
  rw [sum_mulVec,Finset.sum_apply] at h
  exact h

theorem expand_return (l : ∀ e, (d e).Legal k Γ) (i : X) (j : (G i).I)
    (f : Returns x i j ()) (u : (d ((G i).edge j)).K) : Returns (expand d G x) i ⟨j,u⟩ () := by
  obtain ⟨a⟩ := choose_labels (R := old d) G (fun e => (l e).shows)
  rw [← expand_eq d G a]
  apply (separated d a.node (fun w => (a.p w).place.symm.injective)).returns
  intro s
  apply strand_return d a.node i j u s
  apply returns_after_sum
  rw [a.restore]
  exact f

theorem expand_full (l : ∀ e, (d e).Legal k Γ) (f : FullCuts x) :
    FullCuts (expand d G x) := by
  obtain ⟨a⟩ := choose_labels (R := old d) G (fun e => (l e).shows)
  rw [← expand_eq d G a]
  exact flat_full d (N := a.node) (fun i => (a.p i).place.symm.injective) (a.returns f)

end Holant.Layout.Strand
