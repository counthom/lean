import Holant.MeasurementReplicas

/-!
# Signed powers and exact sector labels

The physical paired gates need not be invertible on the ambient space.
Exchange gives the supported inverse. Their product exposes the paired
sector identity. After dividing by the order of the group, summing over
the exact ray labels gives the agreement of the original sectors.
-/

namespace Holant.Measurement
open Matrix
open scoped Kronecker
noncomputable section

variable {W B I : Type} {D G : B → Type}
  {k : Subfield ℂ} {Γ : Menu} {a : Bundle I} {w : Bundle W}

theorem Exposed.swap_kron {M N : I → Sq W}
    (h : Exposed k Γ a (w ⊙ₕ w) (fun x => M x ⊗ₖ N x)) :
    Exposed k Γ a (w ⊙ₕ w) (fun x => N x ⊗ₖ M x) := by
  apply Draw.without_change (h.on_slots (.comm _ _))
  rintro ⟨x, ⟨i,j⟩, ⟨p,q⟩⟩
  exact mul_comm _ _

theorem Exposed.trace_right [Fintype W] {M N : I → Sq W}
    (h : Exposed k Γ a (w ⊙ₕ w) (fun x => M x ⊗ₖ N x)) :
    Exposed k Γ a w (fun x => (N x).trace • M x) := by
  have hp := paired_permutation w w w.dual w.dual
  have he := Draw.perm (.prod (.refl _) hp) h
  have ht := Draw.trace (i := w) (Draw.perm (.symm (.assoc _ _ _)) he)
  apply Draw.without_change ht
  rintro ⟨x, i, j⟩
  change (∑ z, M x i j * N x z z) = (N x).trace * M x i j
  rw [← Finset.mul_sum, mul_comm]
  rfl

namespace Corners
variable [Fintype W] [∀ b, DecidableEq (D b)] [∀ b, Fintype (D b)]
  [∀ b, Group (G b)] [∀ b, Fintype (G b)] (S : Corners W D)
  (P : ∀ b, RaySystem (G b) (D b))

def signed (n : ℤ) (x : Σ b, G b) : Sq W :=
  S.into x.1 ((P x.1).U x.2 ^ n).val

def powerPair (n : ℤ) (x : Σ b, G b) : Sq (W × W) :=
  S.signed P n x ⊗ₖ S.signed P (-n) x

theorem powerPair_one : S.powerPair P 1 = S.paired P := by
  funext x
  simp only [powerPair, paired, signed, letter, partner, zpow_one, _root_.zpow_neg_one]

theorem powerPair_zero (x : Σ b, G b) :
    S.powerPair P 0 x = S.into x.1 1 ⊗ₖ S.into x.1 1 := by
  simp only [powerPair, signed, neg_zero, zpow_zero, Units.val_one]

theorem signed_add (m n : ℤ) (x : Σ b, G b) :
    S.signed P (m+n) x = S.signed P m x * S.signed P n x := by
  rw [signed, signed, signed, S.into_mul, _root_.zpow_add, Units.val_mul]

theorem powerPair_add (m n : ℤ) (x : Σ b, G b) :
    S.powerPair P (m+n) x = S.powerPair P m x * S.powerPair P n x := by
  rw [powerPair, powerPair, powerPair, neg_add, S.signed_add, S.signed_add, mul_kronecker_mul]

variable [Fintype B] [DecidableEq (Σ b, G b)] {t : Bundle (Σ b, G b)}

theorem powerPair_exposed (h : Exposed k Γ t (w ⊙ₕ w) (S.paired P)) (hc : Copies k Γ t)
    (n : ℤ) : Exposed k Γ t (w ⊙ₕ w) (S.powerPair P n) := by
  have h₁ : Exposed k Γ t (w ⊙ₕ w) (S.powerPair P 1) := by rw [S.powerPair_one]; exact h
  have hneg (m : ℤ) (hm : Exposed k Γ t (w ⊙ₕ w) (S.powerPair P m)) :
      Exposed k Γ t (w ⊙ₕ w) (S.powerPair P (-m)) := by
    unfold powerPair at hm ⊢
    rw [neg_neg]
    exact hm.swap_kron
  have hadd (m n : ℤ) (hm : Exposed k Γ t (w ⊙ₕ w) (S.powerPair P m))
      (hn : Exposed k Γ t (w ⊙ₕ w) (S.powerPair P n)) :
      Exposed k Γ t (w ⊙ₕ w) (S.powerPair P (m+n)) := by
    rw [funext (S.powerPair_add P m n)]
    exact hm.mul hn hc
  have hn (l : ℕ) : Exposed k Γ t (w ⊙ₕ w) (S.powerPair P (l : ℤ)) := by
    induction l with
    | zero => simpa only [add_neg_cancel, Nat.cast_zero] using hadd 1 (-1) h₁ (hneg 1 h₁)
    | succ l ih =>
      rw [Nat.cast_succ]
      exact hadd _ _ ih h₁
  cases n with
  | ofNat n => exact hn n
  | negSucc n =>
    rw [show Int.negSucc n = -((n+1 : ℕ) : ℤ) by omega]
    exact hneg _ (hn (n+1))

variable [∀ b, Nonempty (D b)]

def reciprocal (D : B → Type) [∀ b, Fintype (D b)] (x : Σ b, G b) : ℂ :=
  (Fintype.card (D x.1) : ℂ)⁻¹

omit [∀ b, Nonempty (D b)] in
theorem reciprocal_exposed (h : Exposed k Γ t (w ⊙ₕ w) (S.paired P)) (hc : Copies k Γ t) :
    ∃ Δ, Extends k Γ Δ ∧ Draw k Δ t (reciprocal D) := by
  obtain ⟨Δ, e, ht⟩ := hc.reweight h.crossed invMonoidWithZeroHom (fun _ hz => k.inv_mem hz)
  refine ⟨Δ, e, ?_⟩
  apply Draw.without_change ht
  intro x
  change (crossed (S.paired P x))⁻¹ = _
  rw [S.single_trace]
  rfl

theorem projector_exposed (h : Exposed k Γ t (w ⊙ₕ w) (S.paired P)) (hc : Copies k Γ t)
    (hd : Draw k Γ t (reciprocal D)) :
    Exposed k Γ t w (fun x => S.into x.1 1) := by
  have he := S.powerPair_exposed P h hc 0
  rw [funext (S.powerPair_zero P)] at he
  apply Draw.without_change (he.trace_right.weight hc hd)
  rintro ⟨x, y, z⟩
  have hn : (Fintype.card (D x.1) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  change (reciprocal D x • (S.into x.1 1).trace • S.into x.1 1) y z = S.into x.1 1 y z
  rw [S.into_trace, Matrix.trace_one, reciprocal, inv_smul_smul₀ hn]

omit [DecidableEq (Σ b, G b)] in
include P in
theorem sector_average {U : Type} (M : B → Sq U) :
    (∑ x : Σ b, G b, reciprocal D x • reciprocal D x • M x.1) = ∑ b, M b := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro b _
  have hn : (Fintype.card (D b) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  change (∑ _ : G b, (Fintype.card (D b) : ℂ)⁻¹ • (Fintype.card (D b) : ℂ)⁻¹ • M b) = M b
  rw [Finset.sum_const, Finset.card_univ, (P b).size, ← Nat.cast_smul_eq_nsmul ℂ,
    Nat.cast_pow, sq, mul_smul, smul_inv_smul₀ hn, smul_inv_smul₀ hn]

variable [DecidableEq W]

def sectors (ht : ∑ b, S.into b 1 = 1) : Sectors W B where
  proj b := S.into b 1
  nonzero b := fun he => one_ne_zero (S.into_injective b (he.trans (S.into_zero b).symm))
  disjoint b c := by
    split
    · subst c
      rw [S.into_mul, Matrix.mul_one]
    · exact S.into_other ‹b ≠ c› _ _
  total := by
    rw [ht]
    ext i j
    simp [Matrix.one_apply]

theorem sector_labels [Nonempty B] (h : Exposed k Γ t (w ⊙ₕ w) (S.paired P)) (hc : Copies k Γ t)
    (hd : Draw k Γ t (reciprocal D)) (ht : ∑ b, S.into b 1 = 1) :
    ∃ (Δ : Menu) (n : ℕ), Extends k Γ Δ ∧ Labels k Δ n w (fun b => S.into b 1) := by
  have hp := S.projector_exposed P h hc hd
  have hh : Has k Γ (w ⊙ₕ w) (agreement fun b => S.into b 1) := by
    have hu := ((((hp.tensor hp hc).weight hc hd).weight hc hd).sum hc)
    rw [sector_average P (fun b => S.into b 1 ⊗ₖ S.into b 1)] at hu
    exact hu
  have ho (b : B) : Over k (S.into b 1) := (hp.pin hc ⟨b, 1⟩).over hc.over
  exact Extends.labels (S.sectors ht) hc.over ho hh

end Corners
end
end Holant.Measurement
