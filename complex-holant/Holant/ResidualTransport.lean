import Holant.ResidualChain

/-!
# Projective transport through an arbitrary chain

The incoming factor is read in dual coordinates. Both transposes in
its action cancel. The proof compares actual terminal moves, so no
uniqueness assertion about tensor frames is needed.
-/

namespace Holant.Residual
open Matrix Measurement Classical
noncomputable section

variable {A B C D E F W U : Type} [Fintype D] [Fintype E] [Fintype F]
  [DecidableEq D] [DecidableEq E] [DecidableEq F]

namespace NonsingularPair
variable {M : Matrix D E ℂ} {N : Matrix E F ℂ} (h : NonsingularPair M)
include h

theorem mul (g : NonsingularPair N) : NonsingularPair (M * N) := by
  obtain ⟨R, hr, hl⟩ := h
  obtain ⟨S, hs, hk⟩ := g
  refine ⟨S * R, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc M, hs, Matrix.mul_one, hr]
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc S, hl, Matrix.mul_one, hk]

theorem cancel {X Y : Matrix A D ℂ} (he : X * M = Y * M) : X = Y := by
  obtain ⟨R, hr, _⟩ := h
  simpa only [Matrix.mul_assoc, hr, Matrix.mul_one] using congrArg (· * R) he

theorem both : BothWays (fun X Y => X * M = M * Yᵀ) := by
  obtain ⟨R, hr, hl⟩ := h
  constructor
  · intro X
    exact ⟨(R * X * M)ᵀ, by
      rw [transpose_transpose, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hr, Matrix.one_mul]⟩
  · intro Y
    exact ⟨M * Yᵀ * R, by rw [Matrix.mul_assoc, hl, Matrix.mul_one]⟩

end NonsingularPair

variable [Fintype A] [Fintype B] [Fintype C] [Fintype W] [Fintype U]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

namespace Chain

structure Transport (Z : Matrix (A × B) W ℂ) (L : TraceEmbedding D A) (R : TraceEmbedding E B)
    (M : Matrix D E ℂ) : Prop where
  output : Full Z
  input : Full (flip Z)
  regular : NonsingularPair M
  move : ∀ X Y, X * M = M * Y →
    ∀ w, L.repr X * panel Z w = panel Z w * R.repr Y

namespace Transport
variable {L : TraceEmbedding D A} {R : TraceEmbedding E B} {S : TraceEmbedding F C}
  {Z : Matrix (A × B) W ℂ} {Y : Matrix (B × C) U ℂ} {M : Matrix D E ℂ} {N : Matrix E F ℂ}

/-- One step, using the physical relations established by the pair theorem. -/
theorem of_pair (hz : Full Z) (hy : Full (flip Z)) (hm : NonsingularPair M)
    (hb : BothWays (pairMoves L (dualEmbedding R) (Z * Zᴴ)))
    (he : Intertwines (pairMoves L (dualEmbedding R) (Z * Zᴴ)) M) :
    Transport Z L R M := by
  refine ⟨hz, hy, hm, fun X K h => ?_⟩
  obtain ⟨X', hx⟩ := hb.right Kᵀ
  have hh := he _ _ hx
  rw [transpose_transpose] at hh
  have hu := hm.cancel (hh.trans h.symm)
  subst X'
  have hg := (transfer _ _).mp hx
  change ∀ w, L.repr X * panel Z w = panel Z w * (R.repr Kᵀᵀ)ᵀᵀ at hg
  simpa only [transpose_transpose] using hg

variable (h : Transport Z L R M)
include h

/-- Composition keeps unused slots open. This also applies at a return
visit to an old vertex or an old sector. -/
theorem compose (k : Transport Y R S N) :
    Transport (link Z Y) L S (M * N) := by
  refine ⟨h.output.link k.output, Full.other h.input k.input, h.regular.mul k.regular, ?_⟩
  intro X K hx
  obtain ⟨T, ht, ht'⟩ := k.regular
  let V := N * K * T
  have hv : V * N = N * K := by rw [show V = _ from rfl, Matrix.mul_assoc, ht', Matrix.mul_one]
  have hu : X * M = M * V := by
    apply k.regular.cancel
    rw [Matrix.mul_assoc, hx, Matrix.mul_assoc M V, hv, Matrix.mul_assoc M]
  rintro ⟨w, u⟩
  change L.repr X * (panel Z w * panel Y u) = (panel Z w * panel Y u) * S.repr K
  rw [← Matrix.mul_assoc, h.move _ _ hu, Matrix.mul_assoc, k.move _ _ hv, Matrix.mul_assoc]

theorem physical {X : Sq D} {K : Sq E} (he : X * M = M * Kᵀ) :
    pairMoves L (dualEmbedding R) (Z * Zᴴ) X K := by
  apply (transfer _ _).mpr
  change ∀ w, L.repr X * panel Z w = panel Z w * (R.repr Kᵀ)ᵀᵀ
  simpa only [transpose_transpose] using h.move _ _ he

theorem both : BothWays (pairMoves L (dualEmbedding R) (Z * Zᴴ)) := by
  constructor
  · intro X
    obtain ⟨K, he⟩ := h.regular.both.left X
    exact ⟨K, h.physical he⟩
  · intro K
    obtain ⟨X, he⟩ := h.regular.both.right K
    exact ⟨X, h.physical he⟩

theorem intertwines : Intertwines (pairMoves L (dualEmbedding R) (Z * Zᴴ)) M := by
  intro X K hx
  obtain ⟨X', he⟩ := h.regular.both.right K
  have hh := (transfer _ _).mp hx
  have hh' := (transfer _ _).mp (h.physical he)
  have he' : X = X' := L.injective (h.output.cancel fun w => (hh w).trans (hh' w).symm)
  rw [he']
  exact he

/-- Two independent choices on the same projected chain. Only the
ordinary test and the crossed terminal marginal tests are required. -/
theorem compare [Nonempty A] [Nonempty B] [Nonempty D]
    {Z' : Matrix (A × B) U ℂ} {M' : Matrix D E ℂ} (k : Transport Z' L R M')
    (ho : OrdinaryTest (Z * Zᴴ)) (hc : Crossed (Z * Zᴴ) (Z' * Z'ᴴ)) :
    ∃ c : ℂ, c ≠ 0 ∧ M' = c • M := by
  obtain ⟨c, he⟩ := hc.compare ho h.output h.input.fixed
  exact same_pair_ray h.both he h.regular k.regular h.intertwines k.intertwines

end Transport
end Chain
end
end Holant.Residual
