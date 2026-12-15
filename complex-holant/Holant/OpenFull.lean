import Holant.OpenBalance

/-!
# Each occupied slot of the whole open product admits a unit

The proof allows loops, scalar vertices, and cancellation of the
closed value. The same unit test persists in every orbit limit.
-/

open Matrix
noncomputable section
namespace Holant.Layout.Network
open Classical Replica Residual
variable {E X : Type} [Fintype E] [Fintype X] {R : E → Edge} {N : X → Node R}
    {k k' : Subfield ℂ} {Γ : Menu} {x y : Data R N} {t : Choice N} {c : Closed R N}

namespace Frozen
open OpenProduct Strand

theorem merged_unit (h : Minimum k k' Γ R N x y) (f : Regular y) (a : c.Admissible y t)
    (i : X) (j : (N i).I) : HasUnit (merge t x) () ⟨i,j⟩ ((N i).sector (t i) j) := by
  let z := merge t (washed y t)
  have b : BalancedList (catalogue z) := merge_balanced h f a
  have g : Tagged (catalogue z) := tagged (one_closed c t) (fun _ => ()) z
  have d : StableCones ⊤ (catalogue z) := typed_replica (g.all b) ⊤
  apply HasUnit.lift _ (merge_limit t h.orbit)
  apply HasUnit.unscale (fun _ => ∏ i, factor y t i)
  rw [← merge_rescale]
  apply stable_unit d () ⟨i,j⟩ ()
  have e := OpenProduct.marginal (V := fun i => letter R N i (t i))
    (fun i => row R N (washed y t) i (t i)) (washed_row a) i j
  rw [merge_row]
  refine Eq.mpr (congrArg IsUnit e) ?_
  let L := rowAt (row R N y i (t i)) j
  let w := factor y t i
  have n : w ≠ 0 := factor_ne a _
  change IsUnit ((w • L) * (w • L)ᴴ)
  rw [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have u : IsUnit (L * Lᴴ) := (f i).full (h.display i) ⟨t i,a.2 i⟩ j
  rw [Matrix.isUnit_iff_isUnit_det,det_smul]
  exact ((isUnit_iff_ne_zero.mpr (mul_ne_zero n (star_ne_zero.mpr n))).pow _).mul
    ((Matrix.isUnit_iff_isUnit_det _).mp u)

theorem HasUnit.follow {i : X} {j : (N i).I} {s : (edgeAt N i j).I}
    (m : HasUnit x i j s) (h : InOrbit (Vertex.wire (vertices R N)) x y) :
    HasUnit y i j s := by
  obtain ⟨v,hv⟩ := h.replay
  obtain ⟨M,r,l⟩ := m
  obtain ⟨B,hB,e⟩ := ReturnAt.follow hv r
  exact ⟨_,hB,(Matrix.isUnit_iff_isUnit_det _).mpr
    ((e.det hv.1) ▸ (Matrix.isUnit_iff_isUnit_det M).mp l)⟩

end Frozen
end Holant.Layout.Network
