import Holant.MeasurementCornerPair

/-!
# Physical hypotheses for measurement

The first algebra is unital on the whole wire. The second space can be
extended by zero off the matched pairs. The laws are stated on the two
physical spans before choosing any internal decomposition or metric.
-/

namespace Holant
open Matrix Classical
open scoped Kronecker
noncomputable section

variable {W I : Type} [Fintype W] [DecidableEq W]
  {S : Subalgebra ℂ (Sq W)} {H : Submodule ℂ (Sq (W × W))}

namespace Measurement

/-- A nonzero central idempotent on which every central element acts
by scalars. In the semisimple algebra these are the primitive central
idempotents. -/
structure Sector (S : Subalgebra ℂ (Sq W)) (P : Sq W) : Prop where
  mem : P ∈ S
  nonzero : P ≠ 0
  idempotent : P * P = P
  central : ∀ X ∈ S, P * X = X * P
  scalar : ∀ X ∈ S, (∀ Y ∈ S, X * Y = Y * X) → ∃ z : ℂ, P * X = z • P

/-- The two physical levels needed in the uniformly oriented measurement
theorem. The second space only needs to contain tensors and exchanges
supported on a single sector. -/
structure LevelPair (S : Subalgebra ℂ (Sq W)) (H : Submodule ℂ (Sq (W × W))) : Prop where
  faithful : ∀ X ∈ H, (∀ Y ∈ H, (X * Y).trace = 0) → X = 0
  mul : ∀ X ∈ H, ∀ Y ∈ H, X * Y ∈ H
  tensor : ∀ P, Sector S P → ∀ X ∈ S, ∀ Y ∈ S, (P * X) ⊗ₖ (P * Y) ∈ H
  exchange : ∀ P, Sector S P → (P ⊗ₖ P) * realigned (1 : Super W W) ∈ H
  compose : ∀ X ∈ H, ∀ Y ∈ H, contract X Y ∈ H
  trace : ∀ X ∈ H, traceLast X ∈ S

end Measurement

namespace MatrixSystem
open Measurement
variable (d : MatrixSystem S)

local instance : ∀ x, Nonempty (d.parts.W x) := d.parts.neW

theorem central_sector (x : d.X) : Sector S (d.central x) := by
  refine ⟨d.central_mem x, d.central_ne x, by rw [d.central_mul, ite_eq_left rfl],
    fun _ => d.central_commute x, ?_⟩
  intro X hx hc
  let L := d.alg ⟨X, hx⟩
  have he : d.into L = X := by
    change (d.alg.symm (d.alg _)).val = _
    rw [d.alg.symm_apply_apply]
  have hcomm (M : Sq (d.D x)) : L x * M = M * L x := by
    let V : ∀ y, Sq (d.D y) := Pi.single x M
    have hh : L * V = V * L := by
      apply d.inj
      rw [map_mul, map_mul, he]
      exact hc _ (d.alg.symm V).property
    simpa [V] using congrFun hh x
  obtain ⟨c, hc'⟩ := scalar_of_commute_all hcomm
  refine ⟨c, ?_⟩
  rw [d.restrict_letter x hx]
  change (d.sectorFrames.first x).repr (L x) = _
  rw [hc', map_smul, Corners.first_one, d.sector_identity]

theorem central_letter (x : d.X) (M : Sq (d.D x)) :
    d.central x * d.into (Pi.single x M) = d.sectorFrames.into x (M ⊗ₖ 1) := by
  rw [← d.sector_identity, ← d.sector_letter]
  change d.sectorFrames.into x 1 * d.sectorFrames.into x (M ⊗ₖ 1) = _
  rw [Corners.into_mul, Matrix.one_mul]

variable (h : LevelPair S H)
include h

theorem pair_letters (x : d.X) (M N : Sq (d.D x)) :
    d.sectorFrames.pairSpace.into x ((M ⊗ₖ 1) ⊗ₖ (N ⊗ₖ 1)) ∈ H := by
  have hh := h.tensor _ (d.central_sector x) _ (d.alg.symm (Pi.single x M)).property
    _ (d.alg.symm (Pi.single x N)).property
  rw [Corners.pair_kron, ← d.central_letter, ← d.central_letter]
  exact hh

theorem pair_unit (x : d.X) : d.sectorFrames.pairSpace.into x 1 ∈ H := by
  simpa only [one_kronecker_one] using d.pair_letters h x 1 1

def pairCorner (x : d.X) := d.sectorFrames.pairSpace.corner h.mul (d.pair_unit h x)

theorem pair_faithful (x : d.X) : TraceFaithful (d.pairCorner h x) :=
  d.sectorFrames.pairSpace.corner_faithful h.mul (d.pair_unit h x) h.faithful

theorem pair_spans [Fintype I] {F : I → Sq (W × W)}
    (hs : Submodule.span ℂ (Set.range F) = H) (x : d.X) :
    Spans (fun i => d.sectorFrames.pairSpace.pull x (F i)) (d.pairCorner h x) :=
  d.sectorFrames.pairSpace.corner_spans h.mul (d.pair_unit h x) hs

theorem pair_laws (x : d.X) : TwoLevels (d.pairCorner h x) where
  first M N := d.pair_letters h x M N
  exchange := by
    rw [pairCorner, Corners.mem_corner, Corners.exchange_into, d.sector_identity]
    exact h.exchange _ (d.central_sector x)
  compose X hx Y hy := by
    rw [pairCorner, Corners.mem_corner, ← Corners.contract_into]
    exact h.compose _ hx _ hy
  trace_first X hx := by
    have he := h.trace (d.sectorFrames.pairSpace.into x X) hx
    rw [Corners.trace_last_into] at he
    have hh := d.restrict_letter x he
    rw [← d.sector_identity, Corners.into_mul, Matrix.one_mul] at hh
    exact ⟨_, d.sectorFrames.into_injective x hh⟩

end MatrixSystem
end
end Holant
