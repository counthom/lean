import Holant.MeasurementCorners

/-!
# A joint alphabet for the mixed measurements

The crossed trace argument needs no sector-dependent selector. It can use
witnesses in the original alphabet for each fixed sector. After obtaining
commutativity, the one physical realignment works on all sectors at once.
-/

namespace Holant.Measurement.Corners
open Matrix
open scoped Kronecker
noncomputable section

variable {W B I : Type} {D G : B → Type}
  [Fintype W] [DecidableEq W] [∀ b, DecidableEq (D b)] [∀ b, Fintype (D b)]
  (S : Corners W D)

def matrixSpace : Corners (W × W) (fun b => D b × D b) where
  put b := S.put b ⊗ₖ (S.read b)ᵀ
  read b := S.read b ⊗ₖ (S.put b)ᵀ
  same b := by
    rw [← mul_kronecker_mul, ← transpose_mul, S.same, transpose_one, one_kronecker_one]
  other b c h := by
    rw [← mul_kronecker_mul, S.other b c h, zero_kronecker]

omit [DecidableEq W] in
theorem matrixSpace_act (b : B) (T : Super (D b) (D b)) (X : Sq W) :
    act (S.matrixSpace.into b T) X =
      S.into b (act T (S.read b * X * S.put b)) := by
  rw [into, act_mul, act_mul]
  simp only [matrixSpace, into, act_kron, transpose_transpose]

variable [∀ b, Fintype (G b)] [∀ b, Nonempty (D b)]
  {k : Subfield ℂ} {Γ : Menu} {a : Bundle I} {w : Bundle W} {F : I → Sq (W × W)}

section Group
variable [∀ b, Group (G b)] (P : ∀ b, RaySystem (G b) (D b))

omit [DecidableEq W] in
theorem abelian [Fintype I] [DecidableEq I] (h : Exposed k Γ a (w ⊙ₕ w) F)
    (hc : Copies k Γ a) (hq : NoQ k Γ) (hk : ∀ z ∈ k, star z ∈ k)
    (ha : Presents F (S.paired P)) (b : B) (x y : G b) : x * y = y * x := by
  obtain ⟨e, he⟩ := ha.full ⟨b, 1⟩
  obtain ⟨i, hi⟩ := ha.full ⟨b, x⟩
  obtain ⟨j, hj⟩ := ha.full ⟨b, y⟩
  have hd : (Fintype.card (D b) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h₀ : gateOf ((P b).U 1) = 1 := by
    rw [(P b).one, gateOf, inv_one, Units.val_one, one_kronecker_one]
  have h₁ (g : G b) : crossed (gateOf ((P b).U g)) ≠ 0 := by
    rw [crossed_gate]
    exact hd
  have ht := hc.nonvanishing hq hk (h.product h).crossed e i j
    (by rw [he, S.product_trace, h₀, Matrix.mul_one]; rw [← h₀]; exact h₁ 1)
    (by rw [hi, he, S.product_trace, h₀, Matrix.mul_one]; exact h₁ x)
    (by rw [he, hj, S.product_trace, h₀, Matrix.one_mul]; exact h₁ y)
  by_contra hn
  exact ht (by rw [hi, hj, S.product_trace, (P b).crossed_zero hn])

omit [∀ b, Nonempty (D b)] in
theorem mixed_action (x : Σ b, G b) (X : Sq W) :
    act (S.mixed P x) X = ((S.partner P x * X).trace / Fintype.card (D x.1)) • S.letter P x := by
  rw [mixed, paired, ← asEnd_apply, asEnd_smul, asEnd_apply, act_bilinear,
    smul_smul, div_eq_inv_mul]

end Group

variable [∀ b, CommGroup (G b)] (P : ∀ b, RaySystem (G b) (D b))

omit [∀ b, Nonempty (D b)] in
theorem mixed_eq (x : Σ b, G b) :
    S.mixed P x = S.matrixSpace.into x.1 ((P x.1).mixedGate x.2) := by
  apply super_ext
  intro X
  rw [S.mixed_action, S.matrixSpace_act, (P x.1).mixedGate_act]
  change _ = S.into x.1 ((((((P x.1).U x.2)⁻¹).val * (S.read x.1 * X * S.put x.1)).trace /
    Fintype.card (D x.1)) • ((P x.1).U x.2).val)
  rw [S.into_smul, letter, partner, into, Matrix.mul_assoc (S.put x.1), Matrix.mul_assoc,
    trace_mul_comm (S.put x.1)]
  simp only [Matrix.mul_assoc]

variable [Fintype B]

theorem mixed_partial : PartialResolution (S.mixed P) := by
  have he : S.mixed P = fun x : Σ b, G b => S.matrixSpace.into x.1 ((P x.1).mixedGate x.2) :=
    funext (S.mixed_eq P)
  rw [he]
  exact S.matrixSpace.resolution (G := G) (P := fun b => (P b).mixedGate) (fun b => (P b).mixed_resolution)

theorem mixed_sum :
    ∑ x, S.mixed P x = ∑ b, S.matrixSpace.into b 1 := by
  simp_rw [S.mixed_eq]
  exact S.matrixSpace.total (G := G) (P := fun b => (P b).mixedGate) (fun b => (P b).mixed_resolution)

variable [Fintype I] [DecidableEq I]

theorem normalize_mixed (h : Exposed k Γ a (w ⊙ₕ w) F) (hc : Copies k Γ a)
    (ha : Presents F (S.paired P)) :
    ∃ (Δ : Menu) (N : I → Super W W), Extends k Γ Δ ∧ Exposed k Δ a (ends w) N ∧
      Presents N (S.mixed P) ∧ ∀ i g, N i = S.mixed P g → F i = S.paired P g := by
  obtain ⟨Δ, t, ht⟩ := hc.reweight h.crossed invMonoidWithZeroHom (fun _ hz => k.inv_mem hz)
  let N (i : I) := (crossed (F i))⁻¹ • uncouple (F i)
  have he (i : I) (x : Σ b, G b) (hi : F i = S.paired P x) : N i = S.mixed P x := by
    unfold N
    rw [hi, S.single_trace, mixed]
  have hz (i : I) (hi : F i = 0) : N i = 0 := by
    unfold N
    rw [hi]
    exact smul_zero _
  refine ⟨Δ, N, t, (h.uncouple.keep t).weight (hc.keep t) ht, ⟨?_, ?_⟩, ?_⟩
  · intro i
    rcases ha.valid i with h₀|⟨x, h₁⟩
    · exact Or.inl (hz i h₀)
    · exact Or.inr ⟨x, he i x h₁⟩
  · intro x
    obtain ⟨i, hi⟩ := ha.full x
    exact ⟨i, he i x hi⟩
  · intro i x hi
    rcases ha.valid i with h₀|⟨y, h₁⟩
    · exact ((S.mixed_partial P).nonzero x (hi.symm.trans (hz i h₀))).elim
    · rw [(S.mixed_partial P).injective (hi.symm.trans (he i y h₁))]
      exact h₁

theorem mixed_alphabet [Nonempty (Σ b, G b)] [DecidableEq (Σ b, G b)]
    (h : Exposed k Γ a (w ⊙ₕ w) F) (hc : Copies k Γ a) (ha : Presents F (S.paired P)) :
    ∃ (Δ : Menu) (n : ℕ), Extends k Γ Δ ∧ NamedLines k Δ (ends w) (S.mixed P) ∧
      Copies k Δ (label (Σ b, G b) n) ∧ Exposed k Δ (label (Σ b, G b) n) (w ⊙ₕ w) (S.paired P) := by
  obtain ⟨Λ, N, t, hf, hn, he⟩ := S.normalize_mixed P h hc ha
  have hh := S.mixed_partial P
  obtain ⟨Θ, u, hm⟩ := hh.name hf (hc.keep t) hn
  obtain ⟨n, hd, hp⟩ := hh.expose hm
  obtain ⟨Δ, v, hg⟩ := hh.transfer (hf.keep u) (hc.keep (t.trans u)) hn hp hd (h.keep (t.trans u)) he
  exact ⟨Δ, n, (t.trans u).trans v, hm.keep v, hd.keep v, hg⟩

end
end Holant.Measurement.Corners
