import Holant.PathRows

/-!
# Common root algebras with varying spectator dimensions

This comparison uses one endpoint and two choices of frames. No
support assumptions on the individual spectators are required.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Full
open Classical Replica Residual
variable {I A Z S : Type} [Fintype I] [DecidableEq I] {U B W : I → Type}
  {w : ∀ i, Bundle (W i)} {a : Bundle A} {z : Bundle Z} {k : Subfield ℂ} {Γ : Menu}
  [Fintype A] [DecidableEq A] [Fintype Z] [DecidableEq Z] [∀ i, Fintype (W i)]
  {V : S → Type} [∀ r, Fintype (V r)] [∀ r, DecidableEq (V r)] [∀ r, Nonempty (V r)]
  {E : ∀ r, Matrix A (V r) ℂ} {f : Z → Matrix A (∀ i, W i) ℂ}
  (h : Full k Γ z a w E f)

include h

omit [DecidableEq A] [∀ r, Nonempty (V r)] in
theorem trace (r : S) : ReversedTrace (firstTests E f r) := by
  refine h.rows.test h.labels h.site (fun s => ?_) r
  obtain ⟨t,U,u,L,v,l,e,hv⟩ := h.cover s
  exact jointRanges_of_unit (show v*vᴴ ∈ Set.range (firstTests E f s) from
    ⟨t,first_at (h.site.frame _) l e⟩) hv

variable [∀ i, DecidableEq (W i)] [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
  [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)] {r : S} {t g : Z}
  {v : Matrix (V r) (∀ i, U i) ℂ} {L : ∀ i, Matrix (W i) (U i) ℂ}
  {y : Matrix (V r) (∀ i, B i) ℂ} {K : ∀ i, Matrix (W i) (B i) ℂ}

theorem shared (l : ∀ i, Frame (L i)) (e : f t = E r * v * (across L)ᵀ)
    (u : IsUnit (v*vᴴ)) (m : ∀ i, Frame (K i)) (b : f g = E r * y * (across K)ᵀ)
    (n : IsUnit (y*yᴴ)) (i : I) : ToSlot v i = ToSlot y i := by
  let hi := Finset.notMem_empty i
  have he : IsUnit (partialLeft (siteState v i)) := by rwa [siteState_partial]
  have hb : IsUnit (partialLeft (siteState y i)) := by rwa [siteState_partial]
  obtain ⟨d⟩ := ((h.partitions l e u).site hi).block he
  obtain ⟨q⟩ := ((h.partitions m b n).site hi).block hb
  have fe := (congrArg (fun M => siteState M i) e).trans (site_frame w _ _ _ l i)
  have fb := (congrArg (fun M => siteState M i) b).trans (site_frame w _ _ _ m i)
  have heq := same_transfers d q he hb (h.trace r) ((h.link i).cross_trace h.site r)
    (by rw [partial_dropRight,grouped_partial]; exact ⟨_,first_at (h.site.frame _) l e⟩)
    (by rw [partial_dropRight,grouped_partial]; exact ⟨_,first_at (h.site.frame _) m b⟩)
    (PairFamily.member (h.site.frame _) (l i) fe fe) (PairFamily.member (h.site.frame _) (m i) fb fb)
  funext X
  exact propext ((toSlot_iff v hi X).trans ((heq X).trans (toSlot_iff y hi X).symm))

end Holant.Layout.Full
