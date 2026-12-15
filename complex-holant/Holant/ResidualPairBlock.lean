import Holant.ResidualPairCore

/-!
# The tested one-sector marginal and equality at two sites

All three tests may be part of larger families. The second word is
unconstrained apart from actual membership of the indicated contractions
in those families. It need not use the frame of the first word.
-/

namespace Holant.Residual
open Matrix Classical
open scoped Kronecker
noncomputable section

variable {A B I J K : Type} [Fintype A] [Fintype B] {H N : Sq (A × B)}

/-- A nonsingular pure pair, with nonsingular private marginals on
the two sides. The frames need only cover the active subspaces. -/
structure PairBlock (H : Sq (A × B)) where
  D : Type
  E : Type
  F : Type
  [fd : Fintype D]
  [fe : Fintype E]
  [ff : Fintype F]
  [nd : Nonempty D]
  [ne : Nonempty E]
  [nf : Nonempty F]
  L : Matrix A (D × E) ℂ
  R : Matrix B (D × F) ℂ
  M : Sq D
  U : Sq E
  V : Sq F
  left : Frame L
  right : Frame R
  pair : IsUnit M
  first : IsUnit U
  second : IsUnit V
  eqn : H = inFrames L R (pairMarginal M U V)

attribute [instance] PairBlock.fd PairBlock.fe PairBlock.ff PairBlock.nd PairBlock.ne PairBlock.nf

namespace PairBlock
variable (d : PairBlock H)

def reverse : PairBlock (opposite H) where
  D := d.D
  E := d.F
  F := d.E
  L := d.R
  R := d.L
  M := d.Mᵀ
  U := d.V
  V := d.U
  left := d.right
  right := d.left
  pair := (Matrix.isUnit_transpose _).mpr d.pair
  first := d.second
  second := d.first
  eqn := by
    conv_lhs => rw [d.eqn, opposite_frames, opposite_pair]

theorem full_left [DecidableEq A] (h : IsUnit (partialLeft H)) : d.L * d.Lᴴ = 1 := by
  have he : ((d.L * d.Lᴴ) ⊗ₖ (1 : Sq B)) * H = H := by
    conv =>
      lhs; rhs; rw [d.eqn]
    rw [inFrames, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul,
      d.left.left, Matrix.one_mul]
    exact d.eqn.symm
  apply h.mul_left_inj.mp
  rw [Matrix.one_mul, ← partialLeft_mul, he]

include d in
theorem diagonal_unit [DecidableEq A] (h : IsUnit (partialLeft H)) :
    IsUnit (jointCross H H) := by
  have he := d.full_left h
  conv =>
    arg 1
    rw [d.eqn]
  exact jointCross_unit_frames d.left d.right he
    (jointCross_pair_unit d.pair d.first d.second.ne_zero)

end PairBlock

/-- The projections of the triangle decomposition occur in a tested
family. No ordering of the ambient classical labels is required. -/
def TestedPair (F : I → Sq A) (H : Sq (A × B)) : Prop :=
  ∃ d : PairData A B, H = d.gate ∧ ∀ x, pieceProj d.L x ∈ Set.range F

variable [DecidableEq A] [Nonempty A] [Fintype I] {F : I → Sq A}

theorem TestedPair.block (h : TestedPair F H) (hf : ReversedTrace F)
    (hu : IsUnit (partialLeft H)) : Nonempty (PairBlock H) := by
  obtain ⟨d, rfl, ht⟩ := h
  obtain ⟨⟨x⟩, hs⟩ := d.unique_sector hf hu ht
  exact ⟨{ D := d.d.S x
           E := d.d.U x
           F := d.d.V x
           nd := ⟨d.d.s₀ x⟩
           ne := ⟨d.d.u₀ x⟩
           nf := ⟨d.d.v₀ x⟩
           L := piece d.L x
           R := piece d.R x
           M := diagonal (d.p x)
           U := privateGram (d.q x)
           V := privateGram (d.r x)
           left := piece_frame d.left_frame x
           right := piece_frame d.right_frame x
           pair := Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i =>
             isUnit_iff_ne_zero.mpr (d.hp x i))
           first := privateGram_unit _ (d.hq x)
           second := privateGram_unit _ (d.hr x)
           eqn := d.gate_single x }⟩

theorem TestedPair.compare [DecidableEq B] [Nonempty B] [Fintype J] [Fintype K]
    {G : J → Sq (A × A)} {L : K → Sq (B × B)}
    (h : TestedPair F H) (hf : ReversedTrace F) (hg : ReversedTrace G) (hl : ReversedTrace L)
    (hu : IsUnit (partialLeft H)) (hv : IsUnit (partialLeft (opposite H)))
    (hx : jointCross H H ∈ Set.range G) (hy : jointCross H N ∈ Set.range G)
    (hx' : jointCross (opposite H) (opposite H) ∈ Set.range L)
    (hy' : jointCross (opposite N) (opposite N) ∈ Set.range L) :
    ∃ c : ℂ, N = c • H := by
  obtain ⟨d⟩ := h.block hf hu
  exact marginal_of_joint_tests hg hl (d.diagonal_unit hu) (d.reverse.diagonal_unit hv)
    hx hy hx' hy'

end
end Holant.Residual
