import Holant.StrandOrbit

/-!
# Full returns on every new strand

Only the grouped return on the corresponding sector is needed. A
failure of support on a strand would also violate grouped support
after the simultaneous change of coordinates.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Strand
open Classical Replica Residual Reversed Tower Network

variable {E X : Type} {W : E → Port}
variable (d : ∀ e, System (W e)) (N : X → Node (old d))
variable [Fintype E] [Fintype X]

variable {y : After d N} {x : Before d N}

theorem strand_support (i : X) (j : (N i).I) (u : (d ((N i).edge j)).K)
    (s : (d ((N i).edge j)).S) (r : Returns (regroup d N y) i j s) :
    IsUnit (∑ t, (words y i).rows ⟨j,u⟩ s t * ((words y i).rows ⟨j,u⟩ s t)ᴴ) := by
  apply supported_of_separation
  intro L h
  apply axis_detect (D := fun k => (d ((N i).edge j)).V k s) u
  apply r.separate
  rintro ⟨⟨t,a⟩,rfl⟩
  have b : row (pieces d) (split d N) y i t ≠ 0 := by
    intro e
    apply a
    rw [regroup_row,e]
    rfl
  change Residual.axis (D := spaces d N i t j) u L * rowAt (row (old d) N (regroup d N y) i t) j = 0
  rw [regroup_row]
  exact group_kill (V := spaces d N i t) j u L _ (h ⟨⟨t,b⟩,rfl⟩)

theorem strand_return (i : X) (j : (N i).I) (u : (d ((N i).edge j)).K)
    (s : (d ((N i).edge j)).S) (r : Returns x i j s) :
    Returns (ungroup d N x) i ⟨j,u⟩ s := by
  obtain ⟨y,h,g⟩ := word_minimum (ungroup d N x)
  have f := r.transport (regroup_limit d N h)
  exact (returns_of_support g (strand_support d N i j u s f)).lift h

theorem full (r : FullCuts x) : FullCuts (ungroup d N x) :=
  fun i a s => strand_return d N i a.1 a.2 s (r i a.1 s)

omit [Fintype E] [Fintype X] in
theorem separated (h : ∀ i, Function.Injective (N i).sector) :
    Network.Separated (split d N) := by
  intro i a t u e
  obtain ⟨j,g⟩ := Function.ne_iff.mp ((h i).ne (show (t : (N i).label.ι) ≠ u from e))
  let p := d ((N i).edge j)
  have n : Nontrivial p.K := by
    rcases p.repeated with l|m
    · exact (g (l.elim _ _)).elim
    exact m
  by_cases b : j = a.1
  · subst j
    obtain ⟨k,hk⟩ := exists_ne a.2
    exact ⟨⟨a.1,k⟩,fun r => hk (eq_of_heq (Sigma.mk.inj r).2),g⟩
  exact ⟨⟨j,Classical.arbitrary _⟩,fun r => b (congrArg Sigma.fst r),g⟩

end Holant.Layout.Strand
