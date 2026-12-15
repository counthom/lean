import Holant.ResidualTransfer

/-!
# Dimensions and independence of a shared algebra

The doubled support is the image of the shared factor under right
multiplication by the marginal. The rank equals the dimension of that
matrix algebra. Both the marginal ray and the doubled support are fixed
by the one- and two-copy tests, even when the other group changes size.
-/

namespace Holant.Residual
open Matrix Classical
open scoped ComplexOrder
noncomputable section

variable {A B C I J : Type} [Fintype A] [Fintype B] {H : Sq (A × B)}

theorem gram_range (X : Matrix A B ℂ) :
    LinearMap.range (X * Xᴴ).mulVecLin = LinearMap.range X.mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_le
  · rw [mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · exact (Matrix.rank_self_mul_conjTranspose X).ge

theorem leg_iff_range (X : Sq A) :
    IsLeg H X ↔ flat (X * partialLeft H) ∈ LinearMap.range (doubled H).mulVecLin := by
  constructor
  · rintro ⟨Y, he⟩
    exact ⟨flat Y, by rw [he]; rfl⟩
  · rintro ⟨y, hy⟩
    exact ⟨square y, flat_injective hy.symm⟩

namespace PairBlock
variable (d : PairBlock H)

def legEmbedding : Sq d.D →ₗ[ℂ] ((A × A) → ℂ) where
  toFun X := flat (d.factor.repr X * partialLeft H)
  map_add' X Y := by rw [map_add, Matrix.add_mul, flat_add]
  map_smul' z X := by rw [map_smul, Matrix.smul_mul, flat_smul]; rfl

variable [DecidableEq A] [Nonempty A] (hu : IsUnit (partialLeft H))
include hu

omit [Nonempty A] in
theorem leg_injective : Function.Injective d.legEmbedding :=
  fun _ _ he => d.factor.injective (hu.mul_left_inj.mp (flat_injective he))

theorem leg_range : LinearMap.range (doubled H).mulVecLin = LinearMap.range d.legEmbedding := by
  ext y
  constructor
  · intro hy
    let X := square y * (partialLeft H)⁻¹
    have he : X * partialLeft H = square y := by
      rw [show X = _ from rfl, Matrix.mul_assoc,
        nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hu), Matrix.mul_one]
    obtain ⟨K, hk⟩ := d.factor_of_leg hu ((leg_iff_range _).mpr (by rw [he]; exact hy))
    refine ⟨K, ?_⟩
    change flat (d.factor.repr K * partialLeft H) = y
    rw [← hk, he, flat_square]
  · rintro ⟨K, rfl⟩
    exact (leg_iff_range _).mp (d.transfers K).isLeg

theorem doubled_rank : (doubled H).rank = Fintype.card d.D ^ 2 := by
  rw [Matrix.rank, d.leg_range hu, LinearMap.finrank_range_of_inj (d.leg_injective hu),
    Module.finrank_matrix, Module.finrank_self, mul_one, pow_two]

end PairBlock

variable [Fintype C] {N : Sq (A × C)}

theorem IsLeg.transport {X : Sq A} (h : IsLeg H X) {c d : ℂ}
    (hc : partialLeft N = c • partialLeft H)
    (hd : jointCross H H = d • jointCross N N) : IsLeg N X := by
  have he : doubled H * (doubled H)ᴴ = d • (doubled N * (doubled N)ᴴ) :=
    Measurement.realigned_injective hd
  have hy := (leg_iff_range _).mp h
  rw [← gram_range, he] at hy
  obtain ⟨u, hu⟩ := hy
  rw [leg_iff_range, hc, Matrix.mul_smul, flat_smul, ← gram_range]
  apply Submodule.smul_mem
  rw [← hu, mulVecLin_apply, smul_mulVec]
  exact Submodule.smul_mem _ _ ⟨u, rfl⟩

variable [Nonempty A] [DecidableEq A] [DecidableEq B] [DecidableEq C]
  [Fintype I] [Fintype J] {L : I → Sq A} {G : J → Sq (A × A)}

theorem same_transfers (d : PairBlock H) (e : PairBlock N)
    (hu : IsUnit (partialLeft H)) (hv : IsUnit (partialLeft N))
    (hf : ReversedTrace L) (hg : ReversedTrace G)
    (hx : partialLeft H ∈ Set.range L) (hy : partialLeft N ∈ Set.range L)
    (hx' : jointCross H H ∈ Set.range G) (hy' : jointCross N N ∈ Set.range G)
    (X : Sq A) : Transfers H X ↔ Transfers N X := by
  obtain ⟨_, hc⟩ := hf.compare hx hy hu
  obtain ⟨_, hd⟩ := hf.compare hy hx hv
  obtain ⟨_, he⟩ := hg.compare hx' hy' (d.diagonal_unit hu)
  obtain ⟨_, hk⟩ := hg.compare hy' hx' (e.diagonal_unit hv)
  rw [d.transfers_iff_leg hu, e.transfers_iff_leg hv]
  exact ⟨fun h => h.transport hc hk, fun h => h.transport hd he⟩

end
end Holant.Residual
