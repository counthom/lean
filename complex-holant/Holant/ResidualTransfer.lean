import Holant.ResidualLegs

/-!
# The intrinsic algebra shared by a pair of groups

On the support of a one-sector two-site state the transferable operators
are exactly the first matrix factor. They can be recovered as the left
legs of the joint marginal normalized by the first marginal. No change
of the physical coordinates is part of the transfer condition.
-/

namespace Holant.Residual
open Matrix Measurement Classical
open scoped Kronecker
noncomputable section

variable {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C]
  [Fintype D] [Fintype E] [Fintype F]

theorem pair_move (K N M : Sq D) (U : Sq E) (V : Sq F) (h : K * M = M * Nᵀ) :
    ((K ⊗ₖ 1) ⊗ₖ 1) * pairMarginal M U V =
      (1 ⊗ₖ (N ⊗ₖ 1)) * pairMarginal M U V := by
  ext ⟨⟨i, u⟩, ⟨j, v⟩⟩ ⟨⟨s, a⟩, ⟨t, b⟩⟩
  have he := congrArg (fun X => X i j * star (M s t) * U u a * V v b) h
  simp [mul_apply, Fintype.sum_prod_type, one_apply, pairMarginal]
  simp [mul_apply, Finset.sum_mul] at he
  refine Eq.trans ?_ (he.trans ?_)
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => by ring

theorem move_frame [DecidableEq A] [DecidableEq B] [DecidableEq D] [DecidableEq E]
    {L : Matrix A D ℂ} {R : Matrix B E ℂ} (hl : Frame L) (hr : Frame R)
    {X : Sq D} {Y : Sq E} {H : Sq (D × E)} (h : (X ⊗ₖ 1) * H = (1 ⊗ₖ Y) * H) :
    ((L * X * Lᴴ) ⊗ₖ 1) * inFrames L R H =
      (1 ⊗ₖ (R * Y * Rᴴ)) * inFrames L R H := by
  have he := congrArg (fun Z => (L ⊗ₖ R) * Z * (L ⊗ₖ R)ᴴ) h
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc (L ⊗ₖ R) (1 ⊗ₖ Y),
    ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one] at he
  unfold inFrames
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul,
    Matrix.mul_assoc (L * X), hl.eq, Matrix.mul_one, Matrix.one_mul,
    ← Matrix.mul_assoc _ _ (L ⊗ₖ R)ᴴ, ← Matrix.mul_assoc, ← mul_kronecker_mul,
    Matrix.mul_assoc (R * Y), hr.eq, Matrix.mul_one, Matrix.one_mul]
  exact he

omit [Fintype A] in
def IsLeg (H : Sq (A × B)) (X : Sq A) : Prop :=
  ∃ Y : Sq B, X * partialLeft H = Holant.act (doubled H) Y

variable [DecidableEq A] [DecidableEq B] {H : Sq (A × B)} {X : Sq A}

def Transfers (H : Sq (A × B)) (X : Sq A) : Prop :=
  ∃ Y : Sq B, (X ⊗ₖ 1) * H = (1 ⊗ₖ Y) * H

theorem Transfers.isLeg (h : Transfers H X) : IsLeg H X := by
  obtain ⟨Y, he⟩ := h
  exact ⟨Yᵀ, by rw [← partialLeft_mul, he, partialLeft_other]⟩

theorem transfers_gram (Z : Matrix (A × B) C ℂ) :
    Transfers (Z * Zᴴ) X ↔ ∃ Y : Sq B, (X ⊗ₖ 1) * Z = (1 ⊗ₖ Y) * Z := by
  constructor
  · rintro ⟨Y, he⟩
    exact ⟨Y, gram_drop he⟩
  · rintro ⟨Y, he⟩
    exact ⟨Y, by rw [← Matrix.mul_assoc, he, Matrix.mul_assoc]⟩

namespace PairBlock
variable (d : PairBlock H)

def corner : Corners A (fun _ : Unit => d.D × d.E) where
  put := fun _ => d.L
  read := fun _ => d.Lᴴ
  same := fun _ => d.left.eq
  other := fun _ _ h => (h (Subsingleton.elim _ _)).elim

def factor : TraceEmbedding d.D A :=
  (d.corner.embedding ()).after (TraceEmbedding.spectator d.E)

omit [DecidableEq A] [DecidableEq B] in
theorem factor_apply (K : Sq d.D) :
    d.factor.repr K = d.L * (K ⊗ₖ 1) * d.Lᴴ := rfl

omit [DecidableEq B] in
theorem factor_one (hu : IsUnit (partialLeft H)) : d.factor.repr 1 = 1 := by
  rw [d.factor_apply, one_kronecker_one, Matrix.mul_one, d.full_left hu]

theorem transfers (K : Sq d.D) : Transfers H (d.factor.repr K) := by
  let N := (d.M⁻¹ * K * d.M)ᵀ
  have he : K * d.M = d.M * Nᵀ := by
    rw [show N = _ from rfl, transpose_transpose, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp d.pair), Matrix.one_mul]
  refine ⟨d.R * (N ⊗ₖ 1) * d.Rᴴ, ?_⟩
  rw [factor_apply]
  conv_lhs => rhs; rw [d.eqn]
  conv_rhs => rhs; rw [d.eqn]
  exact move_frame d.left d.right (pair_move K N d.M d.U d.V he)

variable [Nonempty A] (hu : IsUnit (partialLeft H))
include hu

omit [DecidableEq B] in
theorem factor_of_leg (hx : IsLeg H X) : ∃ K : Sq d.D, X = d.factor.repr K := by
  obtain ⟨Y, hy⟩ := hx
  obtain ⟨M, hm⟩ := d.leg Y
  let G := d.V.trace • (d.M * d.Mᴴ)
  have hg : IsUnit G := by
    rw [show G = _ from rfl, isUnit_iff_isUnit_det, det_smul]
    exact ((isUnit_iff_ne_zero.mpr (d.trace_ne hu)).pow _).mul
      ((isUnit_iff_isUnit_det _).mp (d.pair.mul ((isUnit_conjTranspose _).mpr d.pair)))
  refine ⟨M * G⁻¹, hu.mul_left_inj.mp ?_⟩
  rw [hy, hm, factor_apply, d.marginal]
  conv_rhs =>
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (d.L * _), d.left.eq,
      Matrix.mul_one, Matrix.mul_assoc d.L, ← mul_kronecker_mul, Matrix.one_mul]
  change _ = d.L * (((M * G⁻¹) * G) ⊗ₖ d.U) * d.Lᴴ
  rw [Matrix.mul_assoc M, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hg),
    Matrix.mul_one]

theorem transfers_iff : Transfers H X ↔ ∃ K : Sq d.D, X = d.factor.repr K := by
  refine ⟨fun h => d.factor_of_leg hu h.isLeg, ?_⟩
  rintro ⟨K, rfl⟩
  exact d.transfers K

include d in
theorem transfers_iff_leg : Transfers H X ↔ IsLeg H X := by
  rw [d.transfers_iff hu]
  refine ⟨?_, d.factor_of_leg hu⟩
  rintro ⟨K, rfl⟩
  exact (d.transfers K).isLeg

end PairBlock
end
end Holant.Residual
