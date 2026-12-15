import Holant.ResidualWord

/-!
# Endpoint tests for a joint marginal

Faithfulness of the second site forces its entire frame to be present
in the two-site block decomposition. The second diagonal contraction is
therefore invertible, without another choice of triangle coordinates.
-/

namespace Holant.Residual
open Matrix Classical
open scoped Kronecker
noncomputable section

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- Membership of the required diagonal and mixed contractions in
actual reversed-trace tests on the two endpoint sectors. -/
def Crossed (H K : Sq (A × B)) : Prop :=
  ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J)
    (F : I → Sq (A × A)) (G : J → Sq (B × B)), ReversedTrace F ∧ ReversedTrace G ∧
    jointCross H H ∈ Set.range F ∧ jointCross H K ∈ Set.range F ∧
    jointCross (opposite H) (opposite H) ∈ Set.range G ∧
    jointCross (opposite K) (opposite K) ∈ Set.range G

theorem PairBlock.other_full {H : Sq (A × B)} (d : PairBlock H)
    (hu : ∀ Y, jointMove H 1 Y → Y = 1) : d.R * d.Rᴴ = 1 := by
  apply hu
  rw [jointMove, one_kronecker_one, Matrix.one_mul]
  conv_rhs => rhs; rw [d.eqn]
  conv_rhs =>
    rw [inFrames, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul,
      Matrix.one_mul, d.right.left]
  exact d.eqn

theorem Crossed.compare [Nonempty A] [Nonempty B] {H K : Sq (A × B)} (h : Crossed H K)
    (ht : OrdinaryTest H) (hu : IsUnit (partialLeft H))
    (hv : ∀ Y, jointMove H 1 Y → Y = 1) : ∃ c : ℂ, K = c • H := by
  obtain ⟨I, J, i, j, F, G, hf, hg, ha, hb, hc, hd⟩ := h
  obtain ⟨d⟩ := ht.block hu
  have he : IsUnit (jointCross (opposite H) (opposite H)) := by
    conv => arg 1; rw [d.reverse.eqn]
    exact jointCross_unit_frames d.reverse.left d.reverse.right (d.other_full hv)
      (jointCross_pair_unit d.reverse.pair d.reverse.first d.reverse.second.ne_zero)
  exact marginal_of_joint_tests hf hg (d.diagonal_unit hu) he ha hb hc hd

variable {I : Type} {V : I → Type} [Fintype I] [DecidableEq I] [∀ i, Fintype (V i)]
  [∀ i, DecidableEq (V i)] {v : (∀ i, V i) → ℂ}

theorem axis_faithful (i : I) (h : IsUnit (rowAt v i * (rowAt v i)ᴴ)) {Y : Sq (V i)}
    (he : axis i Y *ᵥ v = v) : Y = 1 := by
  have hh : Y * rowAt v i = rowAt v i := by
    ext a z
    have hg := congrFun he (putSite i a z)
    rw [axis_action] at hg
    have hx : putSite i a z i = a := by simp [putSite]
    rw [hx] at hg
    simpa only [rowAt, of_apply, putSite_update, mul_apply] using hg
  apply h.mul_left_inj.mp
  rw [← Matrix.mul_assoc, hh, Matrix.one_mul]

theorem link_faithful (i : I) (j : Neighbour i)
    (h : IsUnit (rowAt v j.val * (rowAt v j.val)ᴴ))
    (Y : Sq (V j.val)) (he : jointMove (linkState v i j) 1 Y) : Y = 1 := by
  apply axis_faithful j.val h
  rw [← show axis i (1 : Sq (V i)) *ᵥ v = _ from (moves_iff_joint v i j _ _).mpr he]
  funext x
  simp [axis_action, one_apply]

theorem link_compare [∀ i, Nonempty (V i)] (i : I) (j : Neighbour i)
    (hu : IsUnit (rowAt v i * (rowAt v i)ᴴ)) (hv : IsUnit (rowAt v j.val * (rowAt v j.val)ᴴ))
    (ht : SlotTests (rowAt v i)) {K : Sq (V i × V j.val)}
    (h : Crossed (linkState v i j) K) : ∃ c : ℂ, K = c • linkState v i j := by
  apply h.compare (ht.site (Finset.notMem_empty j)) _ (link_faithful i j hv)
  rw [linkState, siteState_partial]
  exact hu

end
end Holant.Residual
