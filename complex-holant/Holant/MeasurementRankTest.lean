import Holant.MeasurementTraceTranspose
import Holant.MeasurementDisplay
import Holant.SlotFrames

/-!
# Rank one from a bilinear trace test

The scaled letter formed with the bilinear transpose has trace
dimension squared times the rank. Its value at identity is rank
squared times identity. The nonzero-trace word test forces these two
normalizations to agree.
-/

namespace Holant.Measurement
open Matrix
noncomputable section

variable {T I W J : Type} [Fintype T] [DecidableEq T]

theorem traceLetter_action {P : Super T T}
    (hl : ∃ c : ℂ, act (shuffle P) 1 = c • 1)
    (hr : ∃ c : ℂ, act (traceDual (shuffle P)) 1 = c • 1) :
    act (traceLetter P) 1 = (P.trace * P.trace) • (1 : Sq T) := by
  obtain ⟨c, hc⟩ := hl
  obtain ⟨d, hd⟩ := hr
  have he := trace_bend_one P
  have hf := (traceDual_action_one (shuffle P)).trans he
  rw [hc, trace_smul, Matrix.trace_one, smul_eq_mul] at he
  rw [hd, trace_smul, Matrix.trace_one, smul_eq_mul] at hf
  unfold traceLetter
  dsimp only
  rw [traceDual_smul, act_mul, act_scaled, act_scaled, hd, smul_smul, mul_comm _ d, hf,
    act_smul, hc, smul_smul, smul_smul, mul_comm _ c, ← mul_assoc c, he]

theorem idempotent_trace_ne {P : Sq T} (hp : P * P = P) (hn : P ≠ 0) : P.trace ≠ 0 := by
  rw [trace_rank_idem (show IsIdempotentElem P from hp)]
  apply Nat.cast_ne_zero.mpr
  intro hz
  have hh := split_idempotent (show IsIdempotentElem P from hp)
  rw [hz] at hh
  obtain ⟨E, R, he, _⟩ := hh
  exact hn (he.symm.trans (by ext; simp [mul_apply]))

variable [Nonempty T]

theorem traceLetter_rank_one {P : Super T T} (hp : P * P = P) (hn : P ≠ 0)
    (hl : ∃ c : ℂ, act (shuffle P) 1 = c • 1)
    (hr : ∃ c : ℂ, act (traceDual (shuffle P)) 1 = c • 1)
    (hs : ∃ c : ℂ, traceLetter P = c • 1) : P.rank = 1 := by
  obtain ⟨c, hc⟩ := hs
  have hd : (Fintype.card T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have ht := traceLetter_trace hp
  rw [hc, trace_smul, Matrix.trace_one, Fintype.card_prod, Nat.cast_mul, smul_eq_mul,
    ← mul_assoc _ _ P.trace, mul_comm _ P.trace] at ht
  have hct := mul_right_cancel₀ (mul_ne_zero hd hd) ht
  have hu := traceLetter_action hl hr
  rw [hc, act_scaled, act_one, hct] at hu
  have he := smul_left_injective ℂ (one_ne_zero : (1 : Sq T) ≠ 0) hu
  have hv := idempotent_trace_ne hp hn
  have he' : P.trace = 1 := mul_right_cancel₀ hv (show P.trace * P.trace = 1 * P.trace by
    rw [one_mul]; exact he.symm)
  rw [trace_rank_idem (show IsIdempotentElem P from hp)] at he'
  exact_mod_cast he'

variable {F S : Set (Super T T)}

theorem WordTests.rank_one (h : WordTests F S) {P : Super T T}
    (hp : P * P = P) (hn : P ≠ 0)
    (hl : ∃ c : ℂ, act (shuffle P) 1 = c • 1)
    (hr : ∃ c : ℂ, act (traceDual (shuffle P)) 1 = c • 1)
    (hm : traceLetter P ∈ F) : P.rank = 1 := by
  have hd : (Fintype.card T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have ht : (traceLetter P).trace ≠ 0 := by
    rw [traceLetter_trace hp]
    exact mul_ne_zero hd (mul_ne_zero hd (idempotent_trace_ne hp hn))
  obtain ⟨c, _, hc⟩ := h.scalar_of_trace (Submonoid.subset_closure hm) ht
  exact traceLetter_rank_one hp hn hl hr ⟨c, hc⟩

namespace Displays

variable {D : Type} [Fintype W] [Fintype D] [DecidableEq D]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {k : Subfield ℂ} {Γ : Menu} {a : Bundle I} {c : Bundle J} {w : Bundle W}
  {E : TraceEmbedding D W} {M : I → Sq D} {N : J → Sq D}
  {C : Subalgebra ℂ (Sq D)}

theorem word_tests_in (h : Displays k Γ a w E M) (g : Displays k Γ c w E N)
    (ha : Copies k Γ a) (hc : Copies k Γ c) (hq : NoQ k Γ) (hk : ∀ z ∈ k, star z ∈ k)
    (h1 : 1 ∈ Set.range M) (hm : ∀ i, M i ∈ C) (hs : Spans N C) (hf : TraceFaithful C) :
    WordTests (Set.range M) {X | Has k Γ w (E.repr X)} := by
  apply h.word_tests ha hq hk h1
  intro X hx hh
  have hle : Algebra.adjoin ℂ (Set.range M) ≤ C :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hm i)
  apply hf.separates _ (hle hx)
  intro Y hy
  obtain ⟨u, rfl⟩ := hs.rep hy
  rw [blend, Matrix.sum_mul, trace_sum]
  exact Finset.sum_eq_zero fun j _ => by
    rw [Matrix.smul_mul, trace_smul, hh _ (g.pin hc j), smul_zero]

end Displays
end
end Holant.Measurement
