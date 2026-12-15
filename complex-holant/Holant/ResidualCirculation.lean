import Holant.ResidualSite

/-!
# Positive circulation on the state graph

A transition is an occurrence of a nonzero word at a specified position.
Two occurrences can have the same endpoints. The balance hypothesis is
written on the actual sector matrices. Their dimensions may vary.
-/

namespace Holant.Residual
open Matrix Classical
open scoped ComplexOrder
noncomputable section

variable {E S : Type}

/-- Edge lists remember every occurrence, even on a closed walk. -/
inductive Walk (src dst : E → S) : S → S → List E → Prop
  | nil (s : S) : Walk src dst s s []
  | cons (e : E) {s : S} {es : List E} :
      Walk src dst (dst e) s es → Walk src dst (src e) s (e :: es)

namespace Walk
variable {src dst : E → S} {s t u : S} {es fs : List E}

theorem append (h : Walk src dst s t es) (k : Walk src dst t u fs) :
    Walk src dst s u (es ++ fs) := by
  induction h with
  | nil => exact k
  | cons e _ ih => exact cons e (ih k)

theorem step (e : E) : Walk src dst (src e) (dst e) [e] := cons e (.nil _)

end Walk

variable (src dst : E → S) [Fintype S] [Fintype E] [DecidableEq S]

/-- Summing balance over all states reachable from the target of an
edge proves that its source is reachable as well. -/
theorem positive_circulation (w : E → ℂ) (hw : ∀ e, 0 < w e)
    (hb : ∀ s, (∑ e, if src e = s then w e else 0) =
      ∑ e, if dst e = s then w e else 0) (e : E) :
    ∃ es, Walk src dst (src e) (src e) (e :: es) := by
  let R (s : S) := ∃ es, Walk src dst (dst e) s es
  suffices h : R (src e) by obtain ⟨es, he⟩ := h; exact ⟨es, .cons e he⟩
  have hr : R (dst e) := ⟨[], .nil _⟩
  have hs (f : E) (h : R (src f)) : R (dst f) := by
    obtain ⟨es, he⟩ := h
    exact ⟨_, he.append (.step _)⟩
  have mass (v : E → S) :
      (∑ s ∈ Finset.univ.filter R, ∑ f, if v f = s then w f else 0) =
        ∑ f, if R (v f) then w f else 0 := by
    rw [Finset.sum_comm]
    simp
  have h := Finset.sum_congr (s₁ := Finset.univ.filter R) rfl (fun s _ => hb s)
  rw [mass, mass] at h
  by_contra hn
  apply (not_lt_of_ge h.ge)
  apply Finset.sum_lt_sum
  · intro f _
    by_cases hf : R (src f)
    · simp [hf, hs f hf]
    · rw [ite_eq_right (fun h => (hf h).elim)]
      split
      · exact (hw f).le
      · exact le_rfl
  · exact ⟨e, Finset.mem_univ _, by simpa [hn, hr] using hw e⟩

omit [Fintype E] [Fintype S] [DecidableEq S] in
theorem trace_flatten {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (P : Matrix A B ℂ) (Q : Matrix C D ℂ) (r : A × B ≃ C × D)
    (he : ∀ x : A × B, P x.1 x.2 = Q (r x).1 (r x).2) :
    (P * Pᴴ).trace = (Q * Qᴴ).trace := by
  have h := Fintype.sum_equiv r
    (fun x => P x.1 x.2 * star (P x.1 x.2)) (fun y => Q y.1 y.2 * star (Q y.1 y.2))
    (fun x => by rw [he x])
  simpa only [Fintype.sum_prod_type, trace, diag_apply, mul_apply, conjTranspose_apply] using h

/-- A word can be flattened in a different way at each of its ends. -/
theorem closed_of_sector_balance {D : S → Type} {B C : E → Type}
    [∀ s, Fintype (D s)] [∀ e, Fintype (B e)] [∀ e, Fintype (C e)]
    (P : ∀ e, Matrix (D (src e)) (B e) ℂ) (Q : ∀ e, Matrix (D (dst e)) (C e) ℂ)
    (hne : ∀ e, P e ≠ 0)
    (same : ∀ e, ∃ r : D (src e) × B e ≃ D (dst e) × C e,
      ∀ x : D (src e) × B e, P e x.1 x.2 = Q e (r x).1 (r x).2)
    (hb : ∀ s, (∑ e, if h : src e = s then
      cast (congrArg (fun t => Sq (D t)) h) (P e * (P e)ᴴ) else 0) =
        (∑ e, if h : dst e = s then
          cast (congrArg (fun t => Sq (D t)) h) (Q e * (Q e)ᴴ) else 0)ᵀ)
    (e : E) : ∃ es, Walk src dst (src e) (src e) (e :: es) := by
  apply positive_circulation src dst (fun f => (P f * (P f)ᴴ).trace) _ _ e
  · intro f
    rw [trace_mul_comm]
    exact lt_of_le_of_ne (posSemidef_conjTranspose_mul_self _).trace_nonneg
      (fun he => hne f (trace_conjTranspose_mul_self_eq_zero_iff.mp he.symm))
  · intro s
    have he := congrArg Matrix.trace (hb s)
    rw [trace_transpose, trace_sum, trace_sum] at he
    refine Eq.trans ?_ (he.trans ?_) <;> apply Finset.sum_congr rfl <;> intro f _
    · by_cases hf : src f = s
      · subst s; simp
      · simp [hf]
    · by_cases hf : dst f = s
      · subst s
        obtain ⟨r, hr⟩ := same f
        simpa using (trace_flatten (P f) (Q f) r hr).symm
      · simp [hf]

end
end Holant.Residual
