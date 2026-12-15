import Holant.ResidualFactorUnits

/-!
# No additional information from joint sets

The joint transfer algebra is the linear span of products of the two
smaller transfer algebras. All dimensions may differ and the original
slots are permitted to have dimension one.
-/

namespace Holant.Residual
open Matrix Classical
noncomputable section

variable {A B C D I J K L : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [Nonempty A]
  {Z : Matrix (A × B × C) D ℂ}

/-- The product means linear span of products of transferable actions. -/
def sharedProduct (H : Sq (A × B)) (N : Sq (A × C)) : Submodule ℂ (Sq A) :=
  Submodule.span ℂ {T | ∃ X Y, Transfers H X ∧ Transfers N Y ∧ T = X * Y}

theorem sharedProduct_size (b : PairBlock (dropRight (Z * Zᴴ)))
    (c : PairBlock (dropMiddle (Z * Zᴴ))) (hu : IsUnit (partialLeft (Z * Zᴴ))) :
    Fintype.card b.D ^ 2 * Fintype.card c.D ^ 2 ≤
      Module.finrank ℂ (sharedProduct (dropRight (Z * Zᴴ)) (dropMiddle (Z * Zᴴ))) := by
  have hb := factorUnits_spec b.factor (b.factor_one (by rw [partial_dropRight]; exact hu))
  have hc := factorUnits_spec c.factor (c.factor_one (by rw [partial_dropMiddle]; exact hu))
  have hp := hb.product hc (fun i j k l =>
    (transfer_disjoint hu (b.transfers (single i j 1)) (c.transfers (single k l 1))).1)
  have he := hp.span_size
  rw [Fintype.card_prod, mul_pow] at he
  rw [← he]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨⟨i, k⟩, j, l⟩, rfl⟩
  exact Submodule.subset_span ⟨_, _, b.transfers (single i j 1), c.transfers (single k l 1), rfl⟩

theorem sharedProduct_le (d : PairBlock (Z * Zᴴ)) (hu : IsUnit (partialLeft (Z * Zᴴ))) :
    sharedProduct (dropRight (Z * Zᴴ)) (dropMiddle (Z * Zᴴ)) ≤ LinearMap.range d.factor.repr := by
  apply Submodule.span_le.mpr
  rintro _ ⟨X, Y, hx, hy, rfl⟩
  obtain ⟨K, he⟩ := (d.transfers_iff hu).mp (transfer_disjoint hu hx hy).2
  exact ⟨K, he.symm⟩

variable [Fintype I] {G : I → Sq (A × A)}

theorem sharedProduct_eq (d : PairBlock (Z * Zᴴ)) (b : PairBlock (dropRight (Z * Zᴴ)))
    (c : PairBlock (dropMiddle (Z * Zᴴ))) (hu : IsUnit (partialLeft (Z * Zᴴ)))
    (h : TestedDoubled G (Z * Zᴴ)) (hf : ReversedTrace G) :
    sharedProduct (dropRight (Z * Zᴴ)) (dropMiddle (Z * Zᴴ)) = LinearMap.range d.factor.repr := by
  apply Submodule.eq_of_le_of_finrank_le (sharedProduct_le d hu)
  have he := h.rank_bound hf d hu
  rw [d.doubled_rank hu, b.doubled_rank (by rw [partial_dropRight]; exact hu),
    c.doubled_rank (by rw [partial_dropMiddle]; exact hu)] at he
  rw [LinearMap.finrank_range_of_inj d.factor.injective, Module.finrank_matrix,
    Module.finrank_self, mul_one, ← pow_two]
  exact he.trans (sharedProduct_size b c hu)

theorem no_joint_information [Fintype J] [Fintype K] [Fintype L]
    {F : J → Sq A} {P : K → Sq A} {Q : L → Sq A} (hu : IsUnit (partialLeft (Z * Zᴴ)))
    (hs : TestedPair F (Z * Zᴴ)) (hb : TestedPair P (dropRight (Z * Zᴴ)))
    (hc : TestedPair Q (dropMiddle (Z * Zᴴ))) (h : TestedDoubled G (Z * Zᴴ))
    (hf : ReversedTrace F) (hp : ReversedTrace P) (hq : ReversedTrace Q)
    (hg : ReversedTrace G) (X : Sq A) :
    Transfers (Z * Zᴴ) X ↔
      X ∈ sharedProduct (dropRight (Z * Zᴴ)) (dropMiddle (Z * Zᴴ)) := by
  obtain ⟨d⟩ := hs.block hf hu
  obtain ⟨b⟩ := hb.block hp (by rw [partial_dropRight]; exact hu)
  obtain ⟨c⟩ := hc.block hq (by rw [partial_dropMiddle]; exact hu)
  rw [d.transfers_iff hu, sharedProduct_eq d b c hu h hg]
  exact exists_congr fun _ => eq_comm

end
end Holant.Residual
