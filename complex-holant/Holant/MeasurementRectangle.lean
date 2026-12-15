import Holant.MeasurementCopies

/-!
# Nonnegative tests on tuple labels

The label bundle may consist of arbitrarily many physical slots. Taking
the active columns through an image type on this whole bundle lets the
positive minor test operate without identifying the tuple with an atom.
-/

namespace Holant.Measurement.Copies
open Matrix
open scoped ComplexOrder MatrixOrder
noncomputable section

variable {I D : Type} [Fintype I] [DecidableEq I] {k : Subfield ℂ} {Γ : Menu}
variable {a : Bundle I} (h : Copies k Γ a) (hq : NoQ k Γ)
include h hq

theorem positive_minor {M N : Sq I} (hm : Has k Γ a M) (hn : Has k Γ a N)
    (w : I) (hp : ∀ i j, M w i ≠ 0 → M w j ≠ 0 → 0 < N i j)
    (x y : I) (hx : M w x ≠ 0) (hy : M w y ≠ 0) :
    N x x * N y y = N x y * N y x := by
  let J := {i // M w i ≠ 0}
  let e : J → I := Subtype.val
  have : Nonempty J := ⟨⟨x, hx⟩⟩
  have he : Function.Injective e := Subtype.val_injective
  have hd : Has k Γ (a ⊙ₕ a) (diagonal (flat N)) :=
    (h.product h).diagonalize (h.unlinearize hn)
  have f := Extends.power h.over (h.diagonalize (h.row hm w))
    (PowerPoint.support_diag (M w)) (mask_over k _)
  have hz : Has k (arrow a a (mask (M w)) :: Γ) a (embed e * (embed e)ᴴ) := by
    rw [embed_mask (M w)]
    exact .named List.mem_cons_self
  obtain ⟨Δ, b, g, h₁, h₂⟩ := Extends.image f.over (embed_over k e).1 (embed_over k e).2
    (embed_frame he).eq hz
  have hc := restrict_two (hd.keep (f.trans g)) h₁ h₂
  rw [embed_kron, embed_restrict, submatrix_diagonal _ _ (he.prodMap he)] at hc
  have hu : (diagonal (flat N ∘ Prod.map e e)).PosDef :=
    posDef_diagonal_iff.mpr fun t => hp _ _ t.1.property t.2.property
  have hf := (factors_iff_minorLaw _).mp (hq (f.trans g).reach b b _ hc hu)
  let r : J := ⟨x, hx⟩
  let s : J := ⟨y, hy⟩
  simpa only [diagonal_apply_eq, Function.comp_apply, flat, Prod.map, e, r, s] using
    hf r r r r s s s s

theorem minor {M : Sq I} (hm : Has k Γ a M) (hp : ∀ i j, 0 ≤ M i j)
    (w x y : I) (hx : M w x ≠ 0) (hy : M w y ≠ 0) (r s : I) :
    M r x * M s y = M r y * M s x := by
  let v (i : I) := fun j => M j i
  have hs (i : I) : star (v i) = v i :=
    funext fun j => (IsSelfAdjoint.of_nonneg (hp j i)).star_eq
  have hn : v x ≠ 0 := fun he => hx (congrFun he w)
  apply column_minor (hs x) (hs y) hn _ r s
  apply h.positive_minor hq hm ((h.transpose hm).mul hm) w _ x y hx hy
  intro i j hi hj
  rw [mul_apply]
  exact Finset.sum_pos' (fun r _ => mul_nonneg (hp r i) (hp r j))
    ⟨w, Finset.mem_univ _, mul_pos (lt_of_le_of_ne (hp w i) hi.symm)
      (lt_of_le_of_ne (hp w j) hj.symm)⟩

theorem row_minor {M : Sq I} (hm : Has k Γ a M) (hp : ∀ i j, 0 ≤ M i j)
    (x y w : I) (hx : M x w ≠ 0) (hy : M y w ≠ 0) (z : I) :
    M x w * M y z = M y w * M x z :=
  h.minor hq (h.transpose hm) (fun i j => hp j i) w x y hx hy w z

variable [Fintype D]

theorem gram_test {M : I → Sq D} (hm : Has k Γ a (gramTable M)) : GramTest M := by
  intro i j
  by_cases hij : gramTable M i j = 0
  · exact Or.inl hij
  right
  have hii : gramTable M i i ≠ 0 := by
    intro hz
    have he : (M i)ᴴ * M i = 0 := by
      apply trace_conjTranspose_mul_self_eq_zero_iff.mp
      rw [conjTranspose_mul, conjTranspose_conjTranspose]
      exact hz
    exact hij (by simp only [gramTable, of_apply, he, Matrix.zero_mul, trace_zero])
  have he := h.minor hq hm (gramTable_nonnegative _) i i j hii hij i j
  have hs : gramTable M j i = gramTable M i j := trace_mul_comm _ _
  rw [hs, ← sq] at he
  exact he

theorem absolute {T : Sq D} {W : I → Sq D} (ht : Has k Γ a (normTable T W)) :
    AbsoluteRows T (Set.range W) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ hx hy
  have he := h.row_minor hq ht (normTable_nonnegative _ _) x y u
    (normTable_ne_zero.mpr hx) (normTable_ne_zero.mpr hy) v
  apply (pow_left_inj₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by decide : 2 ≠ 0)).mp
  rw [mul_pow, mul_pow]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_mul]
  exact he

theorem rectangular {T : Sq D} {W : I → Sq D}
    (ht : Has k Γ a (continuationTable T W)) :
    Rectangular T (Set.range W) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ hx hy hz
  have he := h.row_minor hq ht (continuationTable_nonnegative _ _) x y u
    (continuationTable_ne_zero.mpr hx) (continuationTable_ne_zero.mpr hy) v
  apply continuationTable_ne_zero.mp
  intro hn
  rw [hn, mul_zero] at he
  exact mul_ne_zero (continuationTable_ne_zero.mpr hy) (continuationTable_ne_zero.mpr hz)
    he.symm

end
end Holant.Measurement.Copies
